module

public import DCH.Hull.ChartSlotGroveDeferredLoop
import Mathlib.Tactic

/-! Reclamation records are private arena rows. They survive subsequent packed merger updates. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Cleanup
open PointerMachine HeapFrame Parametric Kinetic
open Outer (Block)
open Merger.Physical (Cell head)
open Merger.Physical.SourceSplice (Thread)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Fragment Program Ready)
open Lift (Kept)
open Upward (roundPacket Shipment prepaid)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K : Rows 9} {i j node n : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {ranks : Finset ℕ}
  {A B X Y P Q R : List Cell} {S T L : Finset Point} {p : Point} {x y z : Cell}
  {s t u : Machine} {m k frame : Rows 6} {mate next : ℕ → ℕ}

variable {bs : List Bill}

variable {ps : List Point}

/-- Coordinates of the tombstones actually extracted from a deferred hull. -/
def Log (h : Rows 6) : Word → List Point → Prop
  | a,[] => a=.nil
  | a,p::ps => ∃i v,a=.ptr i ∧ h.lookup i=some v ∧ v 0=.scalar p.1 ∧ v 1=.scalar p.2 ∧
      Log h (v 2) ps

def ProtectedLog (H : Rows 9) (m : Rows 6) (mate : ℕ → ℕ) : Word → List Point → Prop
  | a,[] => a=.nil
  | a,p::ps => ∃i v,a=.ptr i ∧ m.lookup i=some v ∧ Outside H mate i ∧
      v 0=.scalar p.1 ∧ v 1=.scalar p.2 ∧ ProtectedLog H m mate (v 2) ps

theorem ProtectedLog.kept (old : ProtectedLog H m mate w ps) (ext : Kept H m mate J k next) :
    ProtectedLog J k next w ps := by
  induction ps generalizing w with
  | nil => exact old
  | cons p ps ih =>
    obtain ⟨i,v,rfl,hit,off,x,y,tail⟩ := old
    obtain ⟨same,away⟩ := ext.spare _ (Finmap.mem_of_lookup_eq_some hit) off
    exact ⟨_,_,rfl,same.trans hit,away,x,y,ih tail⟩

theorem ProtectedLog.log (old : ProtectedLog H m mate w ps) : Log m w ps := by
  induction ps generalizing w with
  | nil => exact old
  | cons p ps ih =>
    obtain ⟨i,v,rfl,hit,_,x,y,tail⟩ := old
    exact ⟨_,_,rfl,hit,x,y,ih tail⟩

theorem Log.move (old : Log m w ps) (ext : ∀i r,m.lookup i=some r → k.lookup i=some r) :
    Log k w ps := by
  induction ps generalizing w with
  | nil => exact old
  | cons p ps ih =>
    obtain ⟨i,v,rfl,hit,x,y,tail⟩ := old
    exact ⟨_,_,rfl,ext _ _ hit,x,y,ih tail⟩

theorem History.taken (trace_ : History hs ranks d node L H J S T bs) :
    (bs.map Bill.point).Nodup ∧ (bs.map Bill.point).toFinset=S \ T := by
  induction trace_ with
  | nil => simp
  | @erase b _ _ _ _ _ _ _ hit tail ih =>
    have sub := tail.tally.1
    rw [List.map_cons,List.nodup_cons,List.toFinset_cons]
    refine ⟨⟨?_,ih.1⟩,?_⟩
    · rw [←List.mem_toFinset,ih.2]
      simp
    rw [ih.2]
    ext q
    have h := @sub q
    simp only [Finset.mem_insert,Finset.mem_sdiff,Finset.mem_erase] at h ⊢
    grind

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Cleanup
