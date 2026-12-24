module

public import DCH.Hull.ChartSlotGrovePersistence
import Mathlib.Tactic

/-! Both private caches and every public occurrence of a pending parent remain present, with only the two physical return words changed. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


open Wire (pair Mounted)
open Merger.Physical.SharedHandle.Alignment (locate)
open Merger.Physical (Cell)
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ} {side : Bool}


open Merger.Physical.SourceSplice (setField set_keys set_read)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Untouched marker Search)
open Lift (Kept)
variable {s t u : Machine} {m k frame : Rows 6} {mate : ℕ → ℕ}
  {base : ℕ}

open JoinDelete (inputsAt)
variable {e : Destination hs ranks d p K} {next : ℕ → ℕ}

open Merger.Physical.SharedHandle.Retained (read_live)
open JoinDelete.Physical.JoinFork (extends_mem)

structure Dormant (v : Layer hs ranks d p H) (L : Rows 9) (w : Word) : Prop where
  back : FingerTree.Code.read L v.x.addr 4=some w
  next_ : FingerTree.Code.read L v.y.addr 4=some (.ptr v.x.addr)
  records : ∀i∈v.pair.issued.ownedRows,∀f : Fin 9,(f≠4 ∨ (i≠v.x.addr ∧ i≠v.y.addr)) →
    FingerTree.Code.read L i f=FingerTree.Code.read H i f
  coord : ∀c : Merger.Physical.Cell,Merger.Physical.Base H c →
    ∀f : Fin 9,f=0 ∨ f=1 → FingerTree.Code.read L c.base f=FingerTree.Code.read H c.base f

theorem dormant (v : Layer hs ranks d p H) (more : Extends H J)
    (back : FingerTree.Code.read K v.x.addr 4=some w)
    (next_ : FingerTree.Code.read K v.y.addr 4=some (.ptr v.x.addr))
    (path : Reached hs ranks d p K v.prior v.nodeOf v.z n (v.stack J w) (.ptr v.y.addr) e v.chosen.lines)
    (done_ : e.Complete s t L) :
    Dormant v L w := by
  have current {i} (hit : i∈v.pair.issued.ownedRows) : i∈K.keys := by
    rw [path.keys,Layer.stack,set_keys,set_keys]
    exact extends_mem more (v.pair.owned_live _ hit)
  have copy {i} (hit : i∈v.pair.issued.ownedRows) : L.lookup i=K.lookup i :=
    done_.fresh e (current hit) (fun hi => v.pair.fresh_ _ hit (extends_mem path.enclosed hi))
  have from_top := v.pair.upper (List.mem_map_of_mem v.top)
  have from_mid := v.pair.lower (List.mem_map_of_mem v.middle)
  refine ⟨by rw [FingerTree.Code.read,copy from_top];exact back,
    by rw [FingerTree.Code.read,copy from_mid];exact next_,?_,?_⟩
  · intro i hit f ne
    have hi := v.pair.owned_live _ hit
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp hi
    have inside : i∈(v.stack J w).keys := path.keys ▸ current hit
    have equal : FingerTree.Code.read L i f=FingerTree.Code.read (v.stack J w) i f := by
      rw [FingerTree.Code.read,FingerTree.Code.read,path.persist done_ inside (v.pair.fresh_ _ hit)]
    have neq₁ : i≠v.x.addr ∨ f≠4 := by tauto
    have neq₂ : i≠v.y.addr ∨ f≠4 := by tauto
    rw [equal,Layer.stack,Merger.Physical.SharedHandle.read_set_other _ _ _ _ _ _ neq₂,
      Merger.Physical.SharedHandle.read_set_other _ _ _ _ _ _ neq₁,
      FingerTree.Code.read,FingerTree.Code.read,more _ _ rd,rd]
  · intro c base_ f hf
    obtain ⟨row,rd,xx,yy⟩ := base_
    have before (f : Fin 9) (hf : f=0 ∨ f=1) :
        FingerTree.Code.read (v.stack J w) c.base f=FingerTree.Code.read H c.base f := by
      have ne : f≠4 := by omega
      rw [Layer.stack,Merger.Physical.SharedHandle.read_set_other _ _ _ _ _ _ (.inr ne),
        Merger.Physical.SharedHandle.read_set_other _ _ _ _ _ _ (.inr ne),
        FingerTree.Code.read,FingerTree.Code.read,more _ _ rd,rd]
    have old := Merger.Physical.SharedHandle.base_copy (c:=c) ⟨row,rd,xx,yy⟩ before
    exact (path.coordinates done_ old f hf).trans (before f hf)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
