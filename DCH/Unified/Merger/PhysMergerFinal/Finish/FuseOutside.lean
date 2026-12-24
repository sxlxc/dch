module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseInventory
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Fuse
open DisjointCoreCreate Chord
variable {x dst : Data} {root : ℕ} {h g base k : Heap}
  {u c : Cut} {d b : Bool} {l r : Loc} {pre vs tail us : List Loc}
  {cs gone : List Cut} {t : TieBookWrapper.Mem}


open TieBookWrapper (Row)
open AdjacentRun
variable {i : ℕ} {v : Loc} {extra : List ℕ} {row : Row}

variable {j : Fin 10} {cs' : List Cut} {f : Heap}

def Unmodified (h g : Heap) (i : ℕ) (j : Fin 10) :=
  ∀ row, h.lookup i = some row → ∃ w, g.lookup i = some w ∧ w j = row j

theorem Unmodified.of_eq (e : g.lookup i = h.lookup i) : Unmodified h g i j :=
  fun _ rd => ⟨_,e.trans rd,rfl⟩

theorem Unmodified.trans (p : Unmodified h g i j) (q : Unmodified g f i j) :
    Unmodified h f i j := by
  intro row rd
  obtain ⟨_,rk,old⟩ := p row rd
  obtain ⟨_,rf,now⟩ := q _ rk
  exact ⟨_,rf,now.trans old⟩

def FixedField (root : ℕ) (cs : List Cut) (vs : List Loc) (i : ℕ) (j : Fin 10) :=
  i ∉ cs.flatMap Cut.ids ∧ (i = root → j ≠ 6 ∧ j ≠ 7) ∧ (i ∈ vs.map Loc.addr → j ≠ 7)

theorem Removed.root_field (del : Removed root d h cs gone cs' k)
    (off : root ∉ cs.flatMap Cut.ids) (lk : h.lookup root = some row) (field : j ≠ cutHeadField d) :
    ∃ z, k.lookup root = some z ∧ z j = row j := by
  induction del with
  | init => exact ⟨_,lk,rfl⟩
  | @drop gone left right h' c prev ih =>
    obtain ⟨q,rd,keep⟩ := ih
    have clear (u) (m : u ∈ left ++ c::right) : root ∉ u.ids :=
      fun hit => off (List.mem_flatMap.mpr ⟨_,prev.order.subset (List.mem_append_right _ m),hit⟩)
    have no : (right.map Cut.addr).head? ≠ some root := by
      intro e
      obtain ⟨_,m,eq⟩ := List.mem_map.mp (List.mem_of_head? e)
      exact clear _ (List.mem_append_right _ (.tail _ m)) (eq ▸ List.mem_cons_self)
    rw [after_drop (clear c (by simp)),CutList.relink,updField_lookup_ne _ _ no]
    unfold bypassCut
    split
    · obtain ⟨_,rd',f⟩ := SpineFront.read_update rd (some root) (cutHeadField d)
        (optPtr (right.map Cut.addr).head?)
      exact ⟨_,rd',by simp [f,field,keep]⟩
    next j e =>
      have nj : j ≠ root := by
        rintro rfl
        obtain ⟨_,m,eq⟩ := List.mem_map.mp (List.mem_of_getLast? e)
        exact clear _ (List.mem_append_left _ m) (eq ▸ List.mem_cons_self)
      exact ⟨_,(updField_lookup_ne _ _ (mt Option.some.inj nj)).trans rd,keep⟩

theorem Removed.preserve (m : Removed root d h cs gone cs' k)
    (fr : FixedField root cs vs i j) : Unmodified h k i j := by
  by_cases same : i = root
  · subst i
    have ne := fr.2.1 rfl
    exact fun _ rd => m.root_field fr.1 rd (by cases d;exact ne.1;exact ne.2)
  exact .of_eq (m.outside (by simp [same,fr.1]))

theorem Model.preserve (m : Model x h root d l r vs gone cs k c g)
    (fr : FixedField root (x.cuts d) vs i j) : Unmodified h g i j := by
  apply (m.removed.preserve fr).trans
  intro row rd
  obtain ⟨_,lk,fields⟩ := m.out.old rd
  refine ⟨_,lk,(fields j).trans (ite_eq_right ?_)⟩
  rintro (⟨e,_⟩|⟨e,rfl⟩|⟨a,j7⟩)
  · obtain ⟨u,mu,rfl⟩ := List.mem_map.mp (List.mem_of_head? e)
    exact fr.1 (List.mem_flatMap.mpr ⟨_,m.removed.order.subset
      (List.mem_append_right _ mu),List.mem_cons_self⟩)
  · have ne := fr.2.1 e.symm
    cases d
    · exact ne.1 rfl
    exact ne.2 rfl
  exact fr.2.2 a j7

theorem Stripped.preserve (m : Stripped x h root d vs gone cs k g)
    (fr : FixedField root (x.cuts d) vs i j) :
    Unmodified h (cleaned k vs) i j := by
  apply (m.removed.preserve fr).trans
  by_cases mv : i ∈ vs.map Loc.addr
  · intro row rd
    obtain ⟨_,w,keep,_⟩ := cleaned_read (vs:=vs) rd
    exact ⟨_,w,keep j (fr.2.2 mv)⟩
  exact .of_eq (cleaned_keep mv)

end Fuse

end DCH.Unified.Merger.PhysMergerFinal.Finish
