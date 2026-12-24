module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Split
public import DCH.Unified.Merger.FingerTree24SplitJoin.Seek
public import DCH.Unified.Merger.FingerTree24SplitJoin.Sever
import Mathlib.Tactic

/-!
Physical 10-field operations on the item-oriented tree of `FingerTree24Mut`.

* `joinRoutine_runs` preserves the exact item lists. The bridge loop visits one
  node pair per common level. The separator is the retained maximum of the
  first operand. Repair and insertion use the same degree credits.
* `boundaryExtract_runs` detaches the first extreme subtree containing
  the pivot. The boundary search bounds its height by the logarithm of
  the smaller side. Deletion repair reclaims any collapsed ancestors.
* `disassemble_runs` descends the pivot path. Each round peels one child
  and uses a horizontal link to splice it at the matching height.
  Each exhausted level closes once. At most five items remain at the leaf.
* `splitAtLogRoutine_runs` needs just the root and pivot. The compatible
  `splitAtRoutine_runs` and `splitAtRoutine_rep_runs` retain the pivot
  on the right and use the same potential scale as join.

Both specifications account for the entire heap, including an arbitrary frame.
-/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical


def entries (xs : List Item) := xs.map fun it => (it.key, it.payload)

/-- Include the empty case in the public endpoint representation. -/
def Rep (root left right : Word) (xs : List (ℝ × Word)) (phi : ℕ) (a : Rows) : Prop :=
  (root = .nil ∧ left = .nil ∧ right = .nil ∧ xs = [] ∧ phi = 0 ∧ a = ∅) ∨
  ∃ p l r, root = .ptr p ∧ left = .ptr l ∧ right = .ptr r ∧ Tree24Rep p l r xs phi a

theorem Model.toRep {root xs phi a} (h : Model root xs phi a) :
    Rep root (endWord false xs) (endWord true xs) (entries xs) phi a := by
  rcases h with ⟨rfl,rfl,rfl,rfl⟩ | ⟨p,rfl,hm⟩
  · exact .inl ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  refine .inr ⟨p,_,_,rfl,?_,?_,hm.toTree24Rep⟩
  · simp [endWord,List.head?_eq_some_head hm.nonempty,optPtr]
  · simp [endWord,List.getLast?_eq_getLast_of_ne_nil hm.nonempty,optPtr]

theorem Rep.unpack {root left right xs phi a} (h : Rep root left right xs phi a) :
    ∃ items, Model root items phi a ∧ entries items = xs ∧
      left = endWord false items ∧ right = endWord true items := by
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨p,l,r,rfl,rfl,rfl,items,eq,hl,hr,hm⟩
  · exact ⟨[],.inl ⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
  exact ⟨items,.inr ⟨p,rfl,hm⟩,eq,by simp [endWord,hl,optPtr],by simp [endWord,hr,optPtr]⟩

theorem joinRoutine_rep_runs {s : Store24} {a b f : Rows} {xs ys : List (ℝ × Word)}
    {p q : ℕ} {first last : Word}
    (hl : Rep (s.reg rRoot) first (s.reg rItem) xs p a)
    (hr : Rep (s.reg rKey) (s.reg rPay) last ys q b)
    (hh : s.heap = a ∪ b ∪ f) (dab : a.Disjoint b) (df : (a ∪ b).Disjoint f)
    (lt : ∀ x ∈ xs, ∀ y ∈ ys, x.1 < y.1) :
    ∃ t z phi work left right,
      joinRoutine.Runs s t work (max s.size (t.size + 1)) ∧
      t.heap = z ∪ f ∧ z.Disjoint f ∧ Rep (t.reg rRoot) left right (xs ++ ys) phi z ∧
      work + C_pot_join * phi ≤ C_pot_join * (p + q) +
        C_join * (1 + Nat.log 2 (min xs.length ys.length + 1)) ∧
      t.size ≤ f.keys.card + 2 * (xs.length + ys.length) ∧
      max s.size (t.size + 1) ≤ f.keys.card + 2 * (xs.length + ys.length) + 1 := by
  obtain ⟨l,ml,rfl,_,gl⟩ := hl.unpack
  obtain ⟨r,mr,rfl,gr,_⟩ := hr.unpack
  have sep : ∀ x ∈ l, ∀ y ∈ r, x.key < y.key :=
    fun _ hx _ hy => lt _ (List.mem_map_of_mem hx) _ (List.mem_map_of_mem hy)
  obtain ⟨t,z,phi,work,run,ht,dz,hm,hw,sz,peak⟩ := joinRoutine_runs ml mr hh dab df gl gr sep
  refine ⟨t,z,phi,work,endWord false (l ++ r),endWord true (l ++ r),run,ht,dz,?_,?_⟩
  · simpa only [entries,List.map_append] using hm.toRep
  · simpa only [entries,List.length_map] using And.intro hw (And.intro sz peak)

theorem splitAtRoutine_rep_runs {s : Mem} {pre suf : List Item} {m : Item} {a f : Rows} {p phi : ℕ}
    (hm : Tree24Model p (pre ++ m :: suf) phi a)
    (hh : s.heap = a ∪ f) (hd : a.Disjoint f)
    (hr : s.reg srcRoot = .ptr p) (hp : s.reg srcItem = .ptr m.addr)
    (gx : s.reg accRoot = endWord false (pre ++ m :: suf))
    (gy : s.reg accItem = endWord true (pre ++ m :: suf)) :
    ∃ t l r q z k root last,
      splitAtRoutine.Runs s t k (f.keys.card + 2 * (pre.length + (m :: suf).length) + C_sp) ∧
      t.heap = l ∪ r ∪ f ∧ l.Disjoint r ∧ (l ∪ r).Disjoint f ∧
      Rep (t.reg srcRoot) (endWord false pre) (endWord true pre) (entries pre) q l ∧
      t.reg accRoot = .ptr root ∧ Tree24Rep root m.addr last (entries (m :: suf)) z r ∧
      k + C_pot_split * (q + z) ≤ C_pot_split * phi +
        C_split * (1 + Nat.log 2 (min pre.length (m :: suf).length + 1)) ∧
      t.size ≤ f.keys.card + 2 * (pre.length + (m :: suf).length) := by
  obtain ⟨t,l,r,q,z,k,run,ht,d,df,ml,mr,hw,sz⟩ := splitAtRoutine_runs hm hh hd hr hp gx gy
  obtain ⟨root,reg,rep⟩ := mr.rep (by simp)
  exact ⟨t,l,r,q,z,k,root,_,run,ht,d,df,ml.toRep,reg,rep,hw,sz⟩

end DCH.Unified.Merger.FingerTree24SplitJoin
