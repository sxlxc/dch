module

public import DCH.IntervalTree.CachedInsert
import Mathlib.Tactic

/-! The cost of rebuilding bounded directories is paid by the nodes
created on child splits. The remaining cost is logarithmic per level. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BTree.Cached
open scoped Classical

def scanPrice (g : ℕ) := 34*g+36
def levelPrice (g : ℕ) := 7*Nat.clog 2 (2*g)+15
def totalNodes (h : ℕ) (u : Growth (Tree h)) := (u.elems.map (nodes h)).sum
def childNodes {h : ℕ} (cs : List (Child (Tree h))) := (cs.map (fun c => nodes h c.data)).sum

private theorem total_succ {h : ℕ} (v : Growth (Tree (h+1))) :
    totalNodes (h+1) v = v.extra+1+childNodes (v.elems.flatMap Store.entries) := by
  cases v with
  | one p => simp [totalNodes,childNodes,Growth.elems,Growth.extra,nodes]
  | two p q => simp [totalNodes,childNodes,Growth.elems,Growth.extra,nodes]; omega

private theorem replacement_nodes {h : ℕ} (p : Store (Tree h)) (x : ℝ) (u : Growth (Tree h)) :
    childNodes (p.replacement x (u.map (entry h))) + nodes h (p.dir.page.position x).val.data =
      childNodes p.entries + totalNodes h u := by
  let pos := p.dir.page.position x
  have old : pos.left ++ pos.val :: pos.right = p.entries := p.dir.page.position_eq x
  change childNodes (pos.left++(u.map _).elems++pos.right)+_ = _
  rw [←old]
  simp [childNodes,totalNodes,Function.comp_def,pos,Nat.add_comm,Nat.add_left_comm]

/-- A newly created node pays the scan of its parent. Currrent subtree
nodes and outgoing splits occur on the left so these charges telescope. -/
theorem grow_cost {g min : ℕ} (hg : 2 ≤ g) (x : ℝ) (h : ℕ) (t : Tree h) (vt : Valid g min h t) :
    let out := grow g x h t
    out.time + scanPrice g*(nodes h t + out.ret.extra) ≤
      scanPrice g*totalNodes h out.ret + (h+1)*levelPrice g := by
  induction h generalizing min with
  | zero =>
    rw [grow]; split_ifs <;>
      simp [nodes,Growth.extra,totalNodes,Growth.elems,levelPrice] <;> omega
  | succ h ih =>
    let z := Directory.seek x t.dir []
    let c := grow g x h z.ret.entry.data
    let es := c.ret.map (entry h)
    let out := t.repair g z.ret es
    have hit : z.ret.entry = (t.dir.page.position x).val := (Directory.seek_spec x t.dir []).1.trans
      (t.dir.page.position_lookup x).symm
    have member : z.ret.entry ∈ t.entries := by
      change z.ret.entry ∈ t.dir.page.entries
      rw [←t.dir.page.position_eq x,hit]; exact List.mem_append_right _ List.mem_cons_self
    have vc := (vt.2 _ member).2
    have child := ih _ vc
    change c.time+scanPrice g*(nodes h z.ret.entry.data+c.ret.extra) ≤
      scanPrice g*totalNodes h c.ret+(h+1)*levelPrice g at child
    have sub := grow_correct g hg x h g z.ret.entry.data vc
    have ⟨children,order,_⟩ := pageReplacement vt x c.ret (hit ▸ sub)
    have width (a) (ha : a ∈ t.replacement x es) : a.lo ≤ a.hi := by
      have ext := good_extrema (children a ha)
      exact (ext.bound _ ext.first).2
    obtain ⟨seq,_,time⟩ := Store.repair_spec hg t vt.1 x es order width
    change out.ret.elems.flatMap Store.entries = _ at seq
    change out.time ≤ 5*t.dir.page.height+5+scanPrice g*es.extra at time
    have actualExtra : es.extra = c.ret.extra := Growth.extra_map ..
    rw [actualExtra] at time
    have seekTime := (Directory.seek_spec x t.dir []).2.2.2.2
    change z.time ≤ 2*t.dir.page.height+1 at seekTime
    have count := replacement_nodes t x c.ret
    rw [←hit] at count
    have total := total_succ out.ret
    rw [seq] at total
    have eq : totalNodes (h+1) out.ret + nodes h z.ret.entry.data =
        nodes (h+1) t + out.ret.extra + totalNodes h c.ret := by
      change _ = 1+childNodes t.entries+_+_
      change totalNodes (h+1) out.ret = out.ret.extra+1+childNodes (t.replacement x es) at total
      change childNodes (t.replacement x es)+_ = _ at count
      omega
    have paid := congrArg (scanPrice g * ·) eq
    simp only [Nat.mul_add] at paid child
    have sh := vt.1.shape
    have lvl : 7*t.dir.page.height+14 ≤ levelPrice g := by unfold levelPrice; omega
    change z.time+c.time+out.time+8+scanPrice g*(nodes (h+1) t+out.ret.extra) ≤
      scanPrice g*totalNodes (h+1) out.ret+((h+1)+1)*levelPrice g
    simp only [Nat.add_mul,Nat.one_mul,Nat.mul_add] at *
    omega

end DCH.IntervalTree.BTree.Cached
