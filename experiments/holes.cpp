// Exhaustive finite check after the two reductions in the paper.
// Build with a C++17 compiler, e.g. g++ -std=c++17 -O3 holes.cpp -o holes.
// Run ./holes 9 for all reduced cases up through nine letters.
// The cache checks the full word on a hit. Eviction only costs time.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <unordered_map>
#include <vector>

using Word = std::uint64_t;
using Count = unsigned long long;
using Letters = std::vector<int>;
constexpr int width = 6;
constexpr Word mask = (1u << width) - 1;
constexpr int limit = 9;
int fib[40] = {0,1,2};
std::unordered_map<Word,int> low_cache;
std::map<int,std::vector<Letters>> blocks;
Count crude_count;

Word pack(const Letters &v) {
    Word w = 0;
    for (auto i=v.rbegin(); i!=v.rend(); ++i) {
        assert(0 < *i && *i <= int(mask));
        w = (w << width) | *i;
    }
    return w;
}

int index_of(int value) {
    assert(value < fib[39]);
    return int(std::upper_bound(fib, fib+40, value) - fib) - 1;
}

// Minimum letter that can ever occur. Sort after each multiset move.
// For the minimum over this entire search, adjacent equal indices and
// adjacent increasing consecutive indices suffice.
int least(const Letters &v) {
    if (v.front()==1) return 1;
    Word key=pack(v);
    auto it=low_cache.find(key);
    if (it!=low_cache.end()) return it->second;
    int ans=v.front();
    for (int p=0; p+1<int(v.size()) && ans>1; ++p) {
        int x=v[p], y=v[p+1];
        if (y>x+1) continue;
        Letters u=v;
        if (x==y) {
            u[p]=std::max(x-2,1);
            u[p+1]=x+1;
        } else {
            u[p]=x+2;
            u.erase(u.begin()+p+1);
        }
        std::sort(u.begin(),u.end());
        ans=std::min(ans,least(u));
    }
    low_cache.emplace(key,ans);
    return ans;
}

// At each rank cut exclude groups with permanently separated letters.
// At cut 0 the test excludes configurations that shift down uniformly.
void consider(const Letters &v) {
    int n=int(v.size()), total=0, bound[limit];
    for (int i=0; i<n; ++i) {
        bound[i]=1+index_of(total);
        total+=fib[v[i]];
    }
    int floor=1000;
    for (int i=n-1; i>=0; --i) {
        floor=std::min(v[i],floor-2);
        if (floor>bound[i]) return;
    }
    ++crude_count;
    for (int i=n-1; i>=0; --i) {
        if (v[i]>bound[i] && least(Letters(v.begin()+i,v.end()))>bound[i]) return;
    }
    blocks[total].push_back(v);
}

void multisets(Letters &v,int n,int first) {
    if (int(v.size())==n) {consider(v);return;}
    for (int a=first; a<=3*n; ++a) {
        v.push_back(a);
        multisets(v,n,a);
        v.pop_back();
    }
}

// Bit i represents length i. Abort on overflow even in release builds.
struct Bits {
    Word lo,hi;
    void include_shift(Bits b) {
        if (b.hi>>63) {std::fprintf(stderr,"length overflow\n");std::abort();}
        hi |= (b.hi<<1) | (b.lo>>63);
        lo |= b.lo<<1;
    }
    int first() const {return lo ? __builtin_ctzll(lo) : 64+__builtin_ctzll(hi);}
    int last() const {return hi ? 127-__builtin_clzll(hi) : 63-__builtin_clzll(lo);}
    int holes() const {
        return last()-first()+1-__builtin_popcountll(hi)-__builtin_popcountll(lo);
    }
};

struct Entry { Word key; Bits value; };
int cache_power=22;
std::vector<Entry> table;

Bits spectrum(Word w) {
    assert(w);
    auto &e=table[(w*11400714819323198485ULL)>>(64-cache_power)];
    if (e.key==w) return e.value;
    Bits s{0,0};
    Word rest=w;
    for (int pos=0; rest>mask; rest>>=width,pos+=width) {
        int x=int(rest&mask), y=int((rest>>width)&mask);
        if (y>x+1) continue;
        Word r=rest>>(2*width);
        if (x>y) r=(((r<<width)|x)<<width)|y;
        else if (x<y) r=(r<<width)|(x+2);
        else if (x==1) r=(r<<width)|2;
        else r=(((r<<width)|(x+1))<<width)|std::max(x-2,1);
        Word v=(w & ((Word(1)<<pos)-1)) | (r<<pos);
        s.include_shift(spectrum(v));
    }
    if (!(s.lo|s.hi)) s.lo=1;
    e={w,s};
    return s;
}

void check(int n) {
    crude_count=0;
    blocks.clear();
    low_cache.clear();
    Letters a;
    multisets(a,n,1);
    low_cache.clear();
    Count types=0, words=0;
    Count expected=0;
    for (const auto &b:blocks) for (const auto &v:b.second) {
        ++types;
        Count a=1,rep=0;
        for (int i=0;i<n;++i) {
            rep = (i>0 && v[i]==v[i-1]) ? rep+1 : 1;
            a = a*(i+1)/rep;
        }
        expected+=a;
    }
    std::printf("length %d: %llu coarse, %llu retained multisets\n",n,crude_count,types);
    std::fflush(stdout);
    Count freq[limit+1]={};
    int largest=0;
    Count z_excess=0, progress=0;
    if (n>=9) {
        std::fprintf(stderr,"%llu reduced words to check\n",expected);
        std::fflush(stderr);
    }
    for (auto &b:blocks) {
        int size=0;
        for (int val=b.first; val>0; val-=fib[index_of(val)]) ++size;
        for (auto &v:b.second) {
            do {
                Bits s=spectrum(pack(v));
                int h=s.holes();
                if (h>std::max(0,n-2)) {
                    std::fprintf(stderr,"counterexample:");
                    for (auto x:v) std::fprintf(stderr," %d",x);
                    std::fprintf(stderr," (%d holes)\n",h);
                    std::exit(1);
                }
                largest=std::max(largest,s.last());
                ++freq[h]; ++words;
                if (h>size) {
                    if (!z_excess) {
                        std::printf("  more holes than terminal terms:");
                        for (auto x:v) std::printf(" %d",x);
                        std::printf("\n");
                        std::fflush(stdout);
                    }
                    ++z_excess;
                }
            } while (std::next_permutation(v.begin(),v.end()));
            if (n>=9 && words-progress>=100000000) {
                std::fprintf(stderr,"%llu / %llu\n",words,expected);
                std::fflush(stderr);
                progress=words;
            }
        }
    }
    if (words!=expected) std::abort();
    std::printf("  %llu words, max length %d, hole frequencies from 0:",words,largest);
    for (int i=0;i<=std::max(0,n-2);++i) std::printf(" %llu",freq[i]);
    std::printf(" (holes > terminal size: %llu)\n",z_excess);
    std::fflush(stdout);
}

int main(int argc,char **argv) {
    int n=argc>1 ? std::atoi(argv[1]) : 6;
    if (n<1 || n>limit) return 2;
    for (int i=3;i<40;++i) fib[i]=fib[i-1]+fib[i-2];
    if (n>=9) cache_power=25;
    table.resize(Word(1)<<cache_power);
    for (int j=1;j<=n;++j) check(j);
    std::puts("No counterexample in the reduced cases.");
}
