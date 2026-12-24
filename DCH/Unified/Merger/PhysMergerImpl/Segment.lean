module

public import DCH.Unified.Merger.PhysMergerImpl.Rows
public import DCH.Unified.Merger.PointerBridgeSearch.Head
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Link
open PointerBridgeSearch
open SymbolicBridgeSearch (SymSearchChain)

/-- The first and last links also cover an empty replacement. -/
def start (r : ℕ) : List ℕ → Word
  | [] => .ptr r
  | a::_ => .ptr a

def finish (l : ℕ) : List ℕ → Word
  | [] => .ptr l
  | a::as => finish a as

def blank (tag : Tag) (x : Point) (l : ℕ) : Row :=
  Function.update (pointRow x tag) 3 (.ptr l)

def forward (v : Row) (w : Word) : Row := Function.update v 4 w
def backward (v : Row) (w : Word) : Row := Function.update v 3 w

def Cells (tag : Tag) (g : Rows 10) (r : ℕ) : ℕ → List Point → List ℕ → Prop
  | _, [], [] => True
  | l, x::xs, a::as =>
    g.lookup a = some (forward (blank tag x l) (start r as)) ∧ Cells tag g r a xs as
  | _, _, _ => False

/-- All new rows belong to the replacement segment. Only its two neighbors
change in the old heap, and the retired row is absent even after allocation. -/
structure Joined (tag : Tag) (h g : Rows 10) (l r v : ℕ) (u w : Row)
    (xs : List Point) (ads : List ℕ) : Prop where
  fresh : ∀ a ∈ ads, a ∉ h
  nd : ads.Nodup
  len : ads.length = xs.length
  keys : g.keys = h.keys.erase v ∪ ads.toFinset
  left : g.lookup l = some (forward u (start r ads))
  right : g.lookup r = some (backward w (finish l ads))
  body : Cells tag g r l xs ads
  keep : ∀ i ∈ h, i ≠ l → i ≠ r → i ≠ v → g.lookup i = h.lookup i

variable {tag : Tag} {h g : Rows 10} {l r v a : ℕ} {u w : Row}
    {x : Point} {xs : List Point} {ads : List ℕ}

theorem Joined.gone (z : Joined tag h g l r v u w xs ads) (m : v ∈ h) : v ∉ g := by
  rw [← Finmap.mem_keys,z.keys,Finset.mem_union,Finset.mem_erase,List.mem_toFinset]
  exact fun hit => hit.elim (fun a => a.1 rfl) (fun b => z.fresh _ b m)

def push (h : Rows 10) (l a : ℕ) (u b : Row) :=
  (h.insert a b).insert l (forward u (.ptr a))

theorem pushed_keys {b : Row} (live : l ∈ h) :
    (push h l a u b).keys = insert a h.keys := by
  rw [push,keys_insert_eq,keys_insert_eq,Finset.insert_eq_of_mem
    (Finset.mem_insert_of_mem (Finmap.mem_keys.mpr live))]

theorem Joined.cons (live : l ∈ h) (fresh : a ∉ h) (victim : v ∈ h)
    (lr : l ≠ r) (lv : l ≠ v)
    (z : Joined tag (push h l a u (blank tag x l)) g a r v (blank tag x l) w xs ads) :
    Joined tag h g l r v u w (x::xs) (a::ads) := by
  have sub (i) (m : i ∈ h) : i ∈ push h l a u (blank tag x l) := by
    rw [← Finmap.mem_keys,pushed_keys live]
    exact Finset.mem_insert_of_mem (Finmap.mem_keys.mpr m)
  have ne : l ≠ a := fun e => fresh (e ▸ live)
  have av : a ≠ v := fun e => fresh (e.symm ▸ victim)
  refine ⟨?_,List.nodup_cons.mpr ⟨?_,z.nd⟩,congrArg Nat.succ z.len,?_,?_,z.right,
    ⟨z.left,z.body⟩,?_⟩
  · intro i mi
    rcases List.mem_cons.mp mi with rfl|m
    · exact fresh
    exact fun k => z.fresh _ m (sub _ k)
  · intro m
    apply z.fresh a m
    rw [← Finmap.mem_keys,pushed_keys live]
    exact Finset.mem_insert_self ..
  · rw [z.keys,pushed_keys live]
    ext i
    simp only [Finset.mem_union,Finset.mem_erase,Finset.mem_insert,List.mem_toFinset,List.mem_cons]
    grind
  · rw [z.keep _ (sub _ live) ne lr lv,push,Finmap.lookup_insert]
    rfl
  intro i mi il ir iv
  have ia : i ≠ a := fun e => fresh (e ▸ mi)
  rw [z.keep _ (sub _ mi) ia ir iv,push,Finmap.lookup_insert_of_ne _ il,
    Finmap.lookup_insert_of_ne _ ia]

end Link

end DCH.Unified.Merger.PhysMergerImpl
