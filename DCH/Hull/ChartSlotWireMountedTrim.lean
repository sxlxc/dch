module

public import DCH.Hull.ChartSlotWirePaths
public import DCH.Hull.ChartSlotShieldCarry
import Mathlib.Tactic

/-! Project caller rows through physical rank changes without replaying a historical merger creation. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical (Extends)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (setField set_keys set_read Thread)
open scoped Classical


variable {H K J : Rows 9} {s t u : Machine} {L R A B X Y Z : List Vertex}
  {x y : Vertex} {d : JoinDelete.Physical.Directory} {i j k n : ℕ} {side : Bool}

open Merger.Physical (Cell)
variable {S T : Finset Point} {l r child leaf root dir : ℕ}
  {base node : ℕ} {rows : List ℕ}


open Epoch.Group.Native (Over)
open Lift (FrameChange Shield trim trim_lookup trim_keys)
variable {m k_ : Rows 6} {U D : Rows 9}

/-- Keep the old child subheap and the current rank table, dropping all
freshly allocated parent cells from this logical projection. -/
def workspace (D U : Rows 9) (k_ : Rows 6) := trim U (D.keys ∪ k_.keys)

theorem workspace_kept (small : D.keys⊆H.keys) :
    Extends (workspace D U k_) (workspace H U k_) := by
  intro i row rd
  simp only [workspace,trim_lookup] at rd ⊢
  split at rd
  · rename_i hit
    rw [ite_eq_left (Finset.union_subset_union small (Finset.Subset.refl _) hit),rd]
  · cases rd

theorem workspace_read (i : ℕ) (hit : i∈H.keys) :
    (workspace H U k_).lookup i=U.lookup i := by
  rw [workspace,trim_lookup,ite_eq_left (Finset.mem_union_left _ hit)]

theorem workspace_ext (D U : Rows 9) (k_ : Rows 6) : Extends (workspace D U k_) U := by
  intro i row rd
  rw [workspace,trim_lookup] at rd
  split at rd
  · exact rd
  · cases rd

theorem workspace_tracks (tracks : Over k_ U) (D : Rows 9) : Over k_ (workspace D U k_) := by
  intro i hi
  rw [←tracks _ hi,Epoch.Group.Native.project_lookup,Epoch.Group.Native.project_lookup,
    workspace,trim_lookup,ite_eq_left (Finset.mem_union_right _ (show i∈k_.keys from hi))]

theorem workspace_frame (more : Extends H J) (held : FrameChange m k_ J U) :
    FrameChange m k_ H (workspace H U k_) := by
  refine ⟨workspace_tracks held.tracks H,?_⟩
  intro i hi off
  obtain ⟨row,rd⟩ := Finmap.mem_iff.mp hi
  obtain ⟨safe,eq⟩ := held.away i (JoinFork.extends_mem more hi) off
  exact ⟨safe,(workspace_read _ hi).trans (eq.trans ((more _ _ rd).trans rd.symm))⟩

theorem workspace_shield (more : Extends H J) (held : Shield J U) (k_ : Rows 6) :
    Shield H (workspace H U k_) := by
  constructor
  · intro i row rd first
    obtain ⟨v,hit,x,y⟩ := held.base _ _ (more _ _ rd) first
    exact ⟨v,(workspace_read _ (Finmap.mem_of_lookup_eq_some rd)).trans hit,x,y⟩
  · intro i row rd valid
    rw [workspace_read _ (Finmap.mem_of_lookup_eq_some rd)]
    apply held.full _ _ (more _ _ rd)
    refine ⟨valid.1,valid.2.imp_right ?_⟩
    rintro (⟨j,v,ptr,hit,link⟩|⟨j,v,ptr,hit,link⟩)
    · exact .inl ⟨j,v,ptr,more _ _ hit,link⟩
    · exact .inr ⟨j,v,ptr,more _ _ hit,link⟩
  · intro i row rd valid
    obtain ⟨j,v,ptr,hit,link⟩ := valid
    obtain ⟨y,read_,x,z⟩ := held.named _ _ (more _ _ rd) ⟨j,v,ptr,more _ _ hit,link⟩
    exact ⟨y,(workspace_read _ (Finmap.mem_of_lookup_eq_some rd)).trans read_,x,z⟩


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
