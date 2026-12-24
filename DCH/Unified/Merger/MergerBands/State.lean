module

public import DCH.Unified.Merger.MergerBands.Reclaim
public import DCH.Unified.Merger.MergerBands.Load
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerBands
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Patch

theorem front {h : Rows 10} {w : Word} {xs : List ℕ} (path : Spine 4 h w xs)
    {j : ℕ} (ptr : w = .ptr j) : j ∈ h.keys := by
  cases xs with
  | nil => change w = .nil at path; simp [path] at ptr
  | cons i xs =>
    obtain ⟨e,r,l,_⟩ := path
    obtain rfl := Word.ptr.inj (e.symm.trans ptr)
    exact Finmap.mem_of_lookup_eq_some l

theorem next {h : Rows 10} {w : Word} {xs : List ℕ} (path : Spine 4 h w xs)
    {i j : ℕ} {r : Row} (m : i ∈ xs) (lk : h.lookup i = some r) (ptr : r 4 = .ptr j) :
    j ∈ h.keys := by
  induction xs generalizing w with
  | nil => contradiction
  | cons k xs ih =>
    obtain ⟨_,v,l,tail⟩ := path
    rcases List.mem_cons.mp m with rfl|m
    · obtain rfl := Option.some.inj (l.symm.trans lk)
      exact front tail ptr
    exact ih tail m

theorem Chain.closed {h : Rows 10} {w : Word} {xs : List Entry} (a : Chain h w xs)
    {i j : ℕ} {r : Row} {f : Fin 10} (lk : h.lookup i = some r) (ptr : r f = .ptr j) :
    j ∈ h.keys := by
  obtain rfl := a.fields _ _ lk _ _ ptr
  have m : i ∈ h.keys := Finmap.mem_of_lookup_eq_some lk
  rw [a.keys,List.mem_toFinset] at m
  exact next a.path m lk ptr

end Patch

/-- The two padded chains and the core share a single externally published
root. The remaining header slots are free for the directional lists. -/
structure Sources (d : Directory) (root : ℕ) (I : Inputs) (loc : LocatorTable)
    (owned : Rows 10) : Prop where
  parts : ∃ dir core l r xs ys x y, CoreRep d dir I loc core ∧
    Patch.Chain l x xs ∧ Patch.Chain r y ys ∧
    xs.map Prod.snd = PerturbBridge.west I ∧ ys.map Prod.snd = PerturbBridge.east I ∧
    r.Disjoint l ∧ (r ∪ l).Disjoint core ∧ root ∉ r ∪ l ∪ core ∧
    owned = (r ∪ l ∪ core).insert root (directoryRow (.ptr dir) y x)
  bases : (∀ p ∈ I.points, d.base p ∉ owned.keys) ∧ Set.InjOn d.base (↑I.points : Set Point)

namespace Sources
variable {d : Directory} {root : ℕ} {I : Inputs} {loc : LocatorTable} {owned : Rows 10}

theorem layout (a : Sources d root I loc owned) : Layout d root I loc owned := by
  obtain ⟨dir,core,l,r,xs,ys,x,y,rep,left,right,_,_,dis,sep,fresh,rfl⟩ := a.parts
  let hdr := directoryRow (.ptr dir) y x
  rw [Finmap.mem_union,not_or] at fresh
  have empty : Blocks hdr [(3,2),(4,3),(5,2),(6,2),(7,3),(8,2),(9,9)] ∅ := by
    have push (i f : Fin 10) (rest : List Slot) (p : hdr i = .nil) (b : Blocks hdr rest ∅) :
        Blocks hdr ((i,f)::rest) ∅ := by
      have z := Blocks.cons (a:=(∅ : Rows 10)) (ads:=[]) (f:=f) (i:=i)
        (fun _ m _ => Finmap.notMem_empty m) (by simp) (by simp) p b
      simpa using z
    repeat' first | apply push | exact Blocks.nil | simp [hdr,directoryRow]
  have last : Blocks hdr [(2,4),(3,2),(4,3),(5,2),(6,2),(7,3),(8,2),(9,9)] l := by
    have z := Blocks.cons (i:=2) (f:=4) (fun _ _ m => Finmap.notMem_empty m) left.keys
      left.nd (by simpa [hdr,directoryRow] using left.path) empty
    simpa using z
  have away := rows_disjoint_comm (rows_disjoint_insert_left (row:=hdr)
    (rows_disjoint_comm sep) fresh.1)
  refine ⟨core,r ∪ l,dir,hdr,rep,by simp [hdr,directoryRow],fresh.2,
    .cons dis right.keys right.nd (by simpa [hdr,directoryRow] using right.path) last,away,?_⟩
  change (r ∪ l ∪ core).insert root hdr = _
  rw [rows_union_comm sep,rows_insert_union fresh.1,rows_union_comm (rows_disjoint_comm away)]

theorem valid_loc (a : Sources d root I loc owned) : loc.Valid I := by
  obtain ⟨_,_,_,_,_,_,_,_,rep,_⟩ := a.parts
  exact rep.valid_loc

theorem live_space (a : Sources d root I loc owned) :
    owned.keys.card = 3*(I.left.length+I.right.length)+10 := by
  obtain ⟨dir,core,l,r,xs,ys,x,y,rep,left,right,wx,ey,dis,sep,fresh,rfl⟩ := a.parts
  have lx := congrArg List.length wx
  have ly := congrArg List.length ey
  simp [PerturbBridge.west,PerturbBridge.east,PerturbBridge.wrap] at lx ly
  rw [keys_insert_card_of_notMem _ (fun m => fresh (Finmap.mem_keys.mp m)),rows_union_card sep,
    rows_union_card dis,rep.live_space,left.keys,right.keys,List.toFinset_card_of_nodup left.nd,
    List.toFinset_card_of_nodup right.nd,List.length_map,List.length_map]
  omega

theorem locator_base (a : Sources d root I loc owned) :
    ∀ p ∈ I.visible, ∃ r, owned.lookup (loc.locate p) = some r ∧ r 0 = .ptr (d.base p) := by
  obtain ⟨_,_,_,_,_,_,_,_,rep,_,_,_,_,_,sep,fresh,rfl⟩ := a.parts
  intro p m
  obtain ⟨r,lk,b⟩ := rep.locator_base p m
  have rd := under sep lk
  have ne : loc.locate p ≠ root := fun e => fresh (e ▸ Finmap.mem_iff.mpr ⟨r,rd⟩)
  exact ⟨r,(Finmap.lookup_insert_of_ne _ ne).trans rd,b⟩

theorem closed_ptrs (a : Sources d root I loc owned) :
    ∀ i r, owned.lookup i = some r → ∀ f : Fin 10, ∀ j, r f = .ptr j →
      j ∈ owned.keys ∨ ∃ p ∈ I.points, j = d.base p := by
  obtain ⟨dir,core,l,r,xs,ys,x,y,rep,left,right,_,_,_,_,_,rfl⟩ := a.parts
  intro i v lk f j ptr
  simp only [keys_insert_eq,Finmap.keys_union,Finset.mem_insert,Finset.mem_union]
  by_cases e : i = root
  · subst i
    rw [Finmap.lookup_insert] at lk
    obtain rfl := Option.some.inj lk
    left;right
    fin_cases f <;> simp [directoryRow] at ptr
    · subst j
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := rep.graph
      exact .inr (Finmap.mem_keys.mpr (Finmap.mem_insert.mpr (.inl rfl)))
    · exact .inl (.inl (Patch.front right.path ptr))
    exact .inl (.inr (Patch.front left.path ptr))
  rw [Finmap.lookup_insert_of_ne _ e] at lk
  by_cases m : i ∈ r ∪ l
  · rw [Finmap.lookup_union_left m] at lk
    by_cases n : i ∈ r
    · rw [Finmap.lookup_union_left n] at lk
      exact .inl (.inr (.inl (.inl (right.closed lk ptr))))
    rw [Finmap.lookup_union_right n] at lk
    exact .inl (.inr (.inl (.inr (left.closed lk ptr))))
  rw [Finmap.lookup_union_right m] at lk
  exact (rep.closed_ptrs _ _ lk f j ptr).imp_left fun z => .inr (.inr z)

end Sources
end DCH.Unified.Merger.MergerBands
