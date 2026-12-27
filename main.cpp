// ABC434 G - Keyboard
// Online, O(N + Q log N) amortized time and O(N) space.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <string>
#include <utility>
#include <vector>

using namespace std;

constexpr int MOD = 998244353;

// One pool for all D_v. Index 0 is the empty tree. Each AVL node stores
// either a digit (negative item) or one reference to another AVL tree.
class Forest {
    struct Node {
        int l = 0, r = 0, item = 0;
        int len = 0, value = 0;
        unsigned char height = 0;
        bool has_ref = false;
    };
    vector<Node> t;
    vector<int> pow10;
    int free_head = 0;

    int make(int item) {
        int x = free_head;
        if (x) {
            free_head = t[x].l;
            t[x] = {};
        } else {
            x = int(t.size());
            t.emplace_back();
        }
        t[x].item = item;
        return pull(x);
    }

    void recycle(int x) {
        t[x].l = free_head;
        free_head = x;
    }

    int width(int item) const { return item < 0 ? 1 : t[item].len; }

    int pull(int x) {
        auto &u = t[x];
        const auto &l = t[u.l], &r = t[u.r];
        u.height = static_cast<unsigned char>(1 + max(l.height, r.height));
        u.has_ref = l.has_ref || r.has_ref || u.item > 0;
        int suffix = width(u.item) + r.len;
        u.len = l.len + suffix;
        int mid = u.item < 0 ? -u.item : t[u.item].value;
        u.value = int((1LL * l.value * pow10[suffix] +
                       1LL * mid * pow10[r.len] + r.value) % MOD);
        return x;
    }

    int rotate_left(int x) {
        int y = t[x].r;
        t[x].r = t[y].l;
        t[y].l = pull(x);
        return pull(y);
    }

    int rotate_right(int x) {
        int y = t[x].l;
        t[x].l = t[y].r;
        t[y].r = pull(x);
        return pull(y);
    }

    int balance(int x) {
        int l = t[x].l, r = t[x].r;
        if (t[l].height > t[r].height + 1) {
            if (t[t[l].r].height > t[t[l].l].height) t[x].l = rotate_left(l);
            return rotate_right(x);
        }
        if (t[r].height > t[l].height + 1) {
            if (t[t[r].l].height > t[t[r].r].height) t[x].r = rotate_right(r);
            return rotate_left(x);
        }
        return pull(x);
    }

    // Join two AVL trees with node x between them, ignoring x's old children.
    int join(int l, int x, int r) {
        if (t[l].height > t[r].height + 1) {
            t[l].r = join(t[l].r, x, r);
            return balance(l);
        }
        if (t[r].height > t[l].height + 1) {
            t[r].l = join(l, x, t[r].l);
            return balance(r);
        }
        t[x].l = l;
        t[x].r = r;
        return pull(x);
    }

    int pop_first(int x, int &first) {
        if (!t[x].l) {
            first = x;
            return t[x].r;
        }
        t[x].l = pop_first(t[x].l, first);
        return balance(x);
    }

    int merge(int l, int r) {
        if (!l || !r) return l ? l : r;
        int x;
        r = pop_first(r, x);
        return join(l, x, r);
    }

    // Rebuild splits only at boundaries of nodes in this layer.
    pair<int, int> split(int x, int k) {
        if (!k) return {0, x};
        if (k == t[x].len) return {x, 0};
        int l = t[x].l, r = t[x].r, end = t[l].len + width(t[x].item);
        if (k <= t[l].len) {
            auto [a, b] = split(l, k);
            return {a, join(b, x, r)};
        }
        assert(k >= end);
        auto [a, b] = split(r, k - end);
        return {join(l, x, a), b};
    }

    int insert_node(int x, int k, int node) {
        if (!x) {
            assert(k == 0);
            return node;
        }
        int left = t[t[x].l].len, end = left + width(t[x].item);
        if (k <= left) {
            t[x].l = insert_node(t[x].l, k, node);
        } else if (k >= end) {
            t[x].r = insert_node(t[x].r, k - end, node);
        } else {
            // Only a cut strictly inside a reference goes down a layer.
            t[x].item = insert_node(t[x].item, k - left, node);
            return pull(x);
        }
        return balance(x);
    }

    int erase_node(int x, int k, int &digit) {
        int left = t[t[x].l].len, end = left + width(t[x].item);
        if (k < left) {
            t[x].l = erase_node(t[x].l, k, digit);
        } else if (k >= end) {
            t[x].r = erase_node(t[x].r, k - end, digit);
        } else {
            if (t[x].item < 0) {
                digit = -t[x].item;
            } else {
                t[x].item = erase_node(t[x].item, k - left, digit);
                if (t[x].item) return pull(x);
            }
            int root = merge(t[x].l, t[x].r);
            recycle(x);
            return root;
        }
        return balance(x);
    }

public:
    explicit Forest(int n) : pow10(n + 1, 1) {
        t.reserve(n + n / 8 + 1);
        t.emplace_back();
        for (int i = 1; i <= n; ++i) pow10[i] = int(10LL * pow10[i-1] % MOD);
    }

    int length(int x) const { return t[x].len; }
    bool has_ref(int x) const { return t[x].has_ref; }
    int append(int a, int b, int len_b) const {
        return int((1LL * a * pow10[len_b] + b) % MOD);
    }

    // During initialization the right links form lists in input order.
    void prepend(int &head, int digit) {
        int x = make(-digit);
        t[x].r = head;
        head = x;
    }

    int build(int &head, int n) {
        if (!n) return 0;
        int l = build(head, n / 2);
        int x = head;
        head = t[x].r;
        t[x].l = l;
        t[x].r = build(head, n - n / 2 - 1);
        return pull(x);
    }

    void insert(int &root, int k, int digit) {
        assert(0 <= k && k <= length(root));
        root = insert_node(root, k, make(-digit));
    }

    int erase(int &root, int k) {
        assert(0 <= k && k < length(root));
        int digit;
        root = erase_node(root, k, digit);
        return digit;
    }

    int prefix(int x, int k) const {
        assert(0 <= k && k <= length(x));
        int result = 0;
        while (k) {
            if (k == t[x].len) return append(result, t[x].value, k);
            int l = t[x].l, item = t[x].item;
            if (k <= t[l].len) {
                x = l;
                continue;
            }
            result = append(result, t[l].value, t[l].len);
            k -= t[l].len;
            if (k < width(item)) {
                x = item;
                continue;
            }
            result = append(result, item < 0 ? -item : t[item].value, width(item));
            k -= width(item);
            x = t[x].r;
        }
        return result;
    }

    // Only search the unprocessed suffix. References opened in this pass
    // may themselves contain references, which must stay intact.
    int expand(int x) {
        int out = 0;
        while (t[x].has_ref) {
            int y = x, k = 0;
            while (true) {
                if (t[t[y].l].has_ref) {
                    y = t[y].l;
                } else {
                    k += t[t[y].l].len;
                    if (t[y].item > 0) break;
                    ++k;
                    y = t[y].r;
                }
            }
            auto [before, rest] = split(x, k);
            int ref;
            x = pop_first(rest, ref);
            out = merge(merge(out, before), t[ref].item);
            recycle(ref);
        }
        return merge(out, x);
    }

    // Each gap between the candidate neighborhoods becomes a single node.
    int pack(int x, int radius, const vector<int> &centers) {
        int out = 0, pos = 0, end = radius, n = length(x);
        auto wrap_gap = [&](int next) {
            auto [direct, rest] = split(x, end - pos);
            auto [gap, tail] = split(rest, next - end);
            out = join(merge(out, direct), make(gap), 0);
            x = tail;
            pos = next;
        };
        for (int c : centers) {
            if (c - radius > end) wrap_gap(c - radius);
            end = max(end, c + radius);
        }
        if (end < n) wrap_gap(n);
        return merge(out, x);
    }
};

// Relative prefix sum minimum, with an absolute cut attaining it.
struct Summary {
    int sum, low, pos;
};

Summary combine(Summary a, Summary b) {
    if (a.low <= a.sum + b.low) return {a.sum + b.sum, a.low, a.pos};
    return {a.sum + b.sum, a.sum + b.low, b.pos};
}

int weight(char c) { return c == 'B' ? -1 : c == 'e' ? 0 : 1; }

class Keyboard {
    int base, height;
    string s;
    vector<Summary> seg;
    vector<int> root, ticks;
    Forest forest;
    vector<int> centers;

    Summary get(int v) const {
        if (v < base) return seg[v];
        int i = v - base, w = weight(s[i]);
        return {w, min(0, w), i + (w < 0)};
    }

    Summary range(int l, int r) const {
        Summary a{0, 0, l}, b{0, 0, r};
        for (l += base, r += base; l < r; l >>= 1, r >>= 1) {
            if (l & 1) a = combine(a, get(l++));
            if (r & 1) b = combine(get(--r), b);
        }
        return combine(a, b);
    }

    // a_v relative to the depth at the left endpoint of v.
    int start(int v) const {
        auto l = get(2*v), r = get(2*v+1);
        return max(l.low, l.sum + r.low);
    }

    void collect(int v, int offset, int h, int len) {
        if (!h || v >= base) return;
        centers.push_back(clamp(offset + start(v), 0, len));
        collect(2*v, offset, h-1, len);
        collect(2*v+1, offset + get(2*v).sum, h-1, len);
    }

    // T_h = 16^h. No packing is needed if 4*T_h covers all of D_v.
    static long long period(int h) { return 1LL << (4*h); }

    void pack(int v, int h) {
        int len = forest.length(root[v]), radius = int(4 * period(h));
        if (len <= radius) return;
        centers.clear();
        int offset = -start(v);
        collect(2*v, offset, h, len);
        collect(2*v+1, offset + get(2*v).sum, h, len);
        sort(centers.begin(), centers.end());
        root[v] = forest.pack(root[v], radius, centers);
    }

    // With time = 0 this also gives the deepest nontrivial initial pack.
    int rebuild_level(int v, int time) const {
        int capacity = base >> bit_width(unsigned(v));  // half the segment
        int h = 1;
        while (4 * period(h) < capacity && time % period(h) == 0) h *= 2;
        return h / 2;
    }

    void moved(int v) {
        if (v >= int(ticks.size())) return;
        int time = ++ticks[v];
        if (time % period(1)) return;
        if (!forest.has_ref(root[v]) && forest.length(root[v]) <= 4 * period(1)) return;
        int h = rebuild_level(v, time);
        for (int p = 1; p <= h; p *= 2) root[v] = forest.expand(root[v]);
        for (int p = h; p; p /= 2) pack(v, p);
    }

    // b[j] = number of pairs crossing the cut inside the height-j ancestor
    // of i. The cut is just after i if on_left, just before i otherwise.
    // Ancestors ending or starting at the cut contribute zero.
    using Path = array<int, 32>;
    Path crossing(int i, bool on_left, int w) const {
        Path b{};
        Summary l{}, r{};
        (on_left ? l : r) = Summary{w, min(w, 0), 0};
        for (int v = base + i, j = 1; v > 1; v >>= 1, ++j) {
            if (v & 1) l = combine(get(v-1), l);
            else r = combine(r, get(v+1));
            b[j] = min(l.sum - l.low, -r.low);
        }
        return b;
    }

    int g(int x) const {
        if (x == 0) return 0;
        auto b = crossing(x, false, weight(s[x]));
        int value = 0;
        for (int j = height; j >= 1; --j) {
            int c = b[j] - b[j-1];
            if (!c) continue;
            int v = (base + x) >> j;
            value = forest.append(value, forest.prefix(root[v], c), c);
        }
        return value;
    }

    struct Interval {
        int l, r;
        // Position in this prefix of the unique depth missing from other.
        int difference(Interval other) const {
            if (l == r) return -1;
            if (l < other.l) return 0;
            if (r > other.r) return r - l - 1;
            return -1;
        }
    };

    void edit(int i, char next) {
        char old = s[i];
        bool digit = old != 'B' && next != 'B';
        // The siblings on this path are unchanged. Compute both paths
        // without modifying the segment tree used by the packing oracle.
        auto before = crossing(i, digit, weight(old));
        auto after = crossing(i, digit, weight(next));
        int delta = digit ? weight(next) - weight(old) : 0;  // change of H_x
        Path queue, insert_at;
        int head = 0, tail = 0;
        for (int j = height; j >= 1; --j) {
            int v = (base + i) >> j;
            // I_v = [H_x - b_v, H_x - b_z), relative to the old H_x.
            Interval a{-before[j], -before[j-1]};
            Interval b{delta - after[j], delta - after[j-1]};
            insert_at[j] = b.difference(a);
            int k = a.difference(b);
            if (k != -1) {
                queue[tail++] = forest.erase(root[v], k);
                moved(v);
            }
        }
        if (digit) {
            if (old == 'e') queue[tail++] = next - '0';
            else {
                assert(tail > 0 && queue[tail-1] == old - '0');
                --tail;
            }
        }
        for (int j = height; j >= 1; --j) {
            if (insert_at[j] == -1) continue;
            int v = (base + i) >> j;
            assert(head < tail);
            forest.insert(root[v], insert_at[j], queue[head++]);
            moved(v);
        }
        assert(head == tail);

        // Now switch the oracle. Each candidate changes by at most one.
        s[i] = next;
        for (int v = (base+i)/2; v; v /= 2) {
            seg[v] = combine(get(2*v), get(2*v+1));
            moved(v);
        }
    }

public:
    explicit Keyboard(string input)
        : base(2 * int(bit_ceil(unsigned(input.size())))),
          height(int(bit_width(unsigned(base))) - 1), s(std::move(input)),
          // Only vertices with segment length > 8*T_1 can need references.
          seg(base), root(base), ticks(base / (8 * period(1))), forest(int(s.size())) {
        s.resize(base, 'B');
        for (int v = base - 1; v; --v) seg[v] = combine(get(2*v), get(2*v+1));

        // Each stack pop contributes one digit to D_LCA(p,q).
        vector<int> stack;
        stack.reserve(base / 2);
        for (int q = 0; q < base; ++q) {
            if (s[q] != 'B') {
                stack.push_back(q);
            } else if (!stack.empty()) {
                int p = stack.back();
                stack.pop_back();
                int v = (base + p) >> bit_width(unsigned(p ^ q));
                forest.prepend(root[v], s[p] - '0');
            }
        }
        for (int v = 1; v < base; ++v) {
            if (!root[v]) continue;
            int len = get(2*v).sum - start(v);
            int head = root[v];
            root[v] = forest.build(head, len);
            assert(!head);
            for (int h = rebuild_level(v, 0); h; h /= 2) pack(v, h);
        }
    }

    void update(int i, char c) {
        if (s[i] == c) return;
        edit(i, 'e');
        edit(i, c);
    }

    int query(int l, int r) const {
        auto a = range(l, r);
        int len = a.sum - a.low;
        if (!len) return -1;
        int result = g(r) - forest.append(g(a.pos), 0, len);
        return result < 0 ? result + MOD : result;
    }
};

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    int n, q;
    string s;
    if (!(cin >> n >> q >> s)) return 0;
    Keyboard keyboard(std::move(s));
    while (q--) {
        int type, i;
        cin >> type >> i;
        if (type == 1) {
            char c;
            cin >> c;
            keyboard.update(i-1, c);
        } else {
            int r;
            cin >> r;
            cout << keyboard.query(i-1, r) << '\n';
        }
    }
}
