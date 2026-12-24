module

public import DCH.Merger.Machine.ReplaceStartFrame
public import DCH.Merger.Machine.ReplaceStartDirectory

/-! Attach the funded finger directory without disturbing a single
payload, union address, room or predecessor/successor field. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean
open scoped Classical



namespace Startup
namespace Source
variable {I : Inputs} {h : Storage} {A B : List Cell} {loc : Point→ℕ}
    {room : Point → Bool → ℕ} {ids : List ℕ} {out : Mem}

open Reclaim (Keeps)
namespace Layout
variable {u : Layout} {k : Storage} {j : ℕ} {q : Point}

def attach (u : Layout) (h : Storage) := Tips.installed u.root u.source h

theorem away (u : Layout) (m : j∈h.keys) (off : j≠u.root) : Keeps h (u.attach h) j := by
  have fresh : j≠Tips.fresh h := fun eq => (show Tips.fresh h∉h.keys from EventPacket.absent h) (eq ▸ m)
  have miss (k : Storage) (w : Word) : (setField k u.root 0 w).lookup j=k.lookup j := by
    unfold setField
    split
    · rfl
    · exact Finmap.lookup_insert_of_ne _ off
  unfold Keeps attach
  rw [(Tips.setup_eq ..).1,miss,repaint_frame _ _ _ _ _ fresh,Tips.blank,Finmap.lookup_insert_of_ne _ fresh]

theorem Base.room_live (b : u.Base I h) (m : q∈u.coords) (g : Bool) : u.room q g∈h.keys :=
  Retained.read_live ((b.rooms.slots q m).empty g rfl)

theorem Base.attached (b : u.Base I h) : u.Base I (u.attach h) := by
  obtain ⟨_,t⟩ := b.ready
  have old (i) (m : i∈u.owned) := b.primary.rows m
  apply b.stable
  · constructor
    · intro i m f ne
      apply Tips.preserve _ _ _ (old _ List.mem_cons_self) i f _ (.inr ne)
      apply old
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl <;> simp [owned,footprint]
    · intro q m
      have a := List.mem_map_of_mem (f:=Cell.addr) m
      have c := List.mem_map_of_mem (f:=Cell.base) m
      have names : q.addr≠u.root :=
        fun eq => t.reserved List.mem_cons_self (List.mem_append_left _ (eq ▸ a))
      have bases : q.base≠u.root :=
        fun eq => t.reserved List.mem_cons_self (List.mem_append_right _ (eq ▸ c))
      exact ⟨u.away (old _ (.tail _ (.tail _ (.tail _ (List.mem_append_left _ (List.mem_append_left _ a)))))) names,
        u.away (old _ (.tail _ (.tail _ (.tail _ (List.mem_append_left _ (List.mem_append_right _ c)))))) bases⟩
    · intro e me
      have live := List.mem_map_of_mem (f:=Item.addr) me
      exact u.away (old _ (.tail _ (.tail _ (.tail _ (List.mem_append_right _ live))))) (t.privateHeaders e me).2.2
  · intro q m g
    exact u.away (b.room_live m g) (fun eq => b.private_ q m g (List.mem_cons.mpr (.inl eq)))

def Directory (u : Layout) (dir : ℕ) (h : Storage) :=
  read h u.root 0=some (.ptr dir) ∧ RayScan.Directory h dir u.source ∧
    RayScan.Table h dir (fun _ => none) ∧ dir∉u.owned ∧
    (∀q∈u.coords,∀g,u.room q g≠dir) ∧ dir∈h.keys

theorem Base.installed (b : u.Base I h) : u.Directory (Tips.fresh h) (u.attach h) := by
  have root := b.primary.rows (j:=u.root) List.mem_cons_self
  have unused : Tips.fresh h∉h.keys := EventPacket.absent h
  obtain ⟨cached,table⟩ := Tips.contents u.source root
  exact ⟨Tips.parent _ root,cached,table,fun m => unused (b.primary.rows m),
    fun q m g eq => unused (eq ▸ b.room_live m g),by rw [attach,Tips.keys]; exact Finset.mem_insert_self ..⟩

end Layout

end Source

end Startup

end DCH.Merger.Physical.PaperReplace
