module

public import DCH.Merger.Machine.ReplaceRetireTarget

/-! A live-space allowance for exclusive inputs. Besides the source cells and rooms it counts the three headers, event directory, site header, selector handles, events, directional owners, crossing faces and site rows. -/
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


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)


namespace Reclaim
variable {h k : Storage} {dead : List ℕ} {i j : ℕ}
  {root l r dir : ℕ} {A B : List Cell} {es : List Item} {room : Point→Bool→ℕ}
  {addr : Tagged→ℕ} {old : Ray→Option RayRow} {atlas : Atlas I (fun g => cells g A B)}
  {reg : Fin 10→Word}
local notation "sourceRows" => footprint root l r A B es
local notation "represented" => BridgeImage h I root l r A B es room dir addr old atlas
local notation "saved" id:max => ArchiveRow h I (footprint root l r A B es) room dir addr id

variable {X : Finset Point} {f : Cabinet I d X} {K : Inputs} {m n : ℕ}

def capacity (I : Inputs) (d : Bool) (n : ℕ) :=
  5*(1+I.left.length+I.right.length)+(I.side (!d)).toFinset.card+
    I.eventSet.card+3*(finiteTags I).card+n

def Fits (f : Cabinet I d X) :=
  f.image.heap.keys.card≤capacity I d f.arc.rows.length

theorem capacity_linear (ok : f.Valid) (gp : GeneralPosition I.points) (ex : exclusive I) :
    capacity I d f.arc.rows.length≤22*(1+I.left.length+I.right.length) := by
  have bound := ok.volume gp ex
  unfold IndexedArchive.volume ArchiveSpace.volume at bound
  have len := ok.shelled.stationed.ported.tapes.base.main.housed.marked.resident.image.length_eq
  have src := source_count I d
  have total := event_count I
  have tags : (finiteTags I).card≤I.eventSet.card := Finset.card_filter_le ..
  unfold capacity
  omega

theorem Fits.linear (fit : Fits f) (ok : f.Valid) (gp : GeneralPosition I.points) (ex : exclusive I) :
    f.image.heap.keys.card≤22*(1+I.left.length+I.right.length) :=
  fit.trans (capacity_linear ok gp ex)

theorem erased_size (nd : dead.Nodup) (alive : ∀i∈dead,i∈h.keys) :
    (eraseAll h dead).keys.card+dead.length=h.keys.card := by
  have sub : dead.toFinset⊆h.keys := fun _ m => alive _ (List.mem_toFinset.mp m)
  rw [eraseAll_keys,←List.toFinset_card_of_nodup nd]
  exact Finset.card_sdiff_add_card_eq_card sub

theorem tag_balance (I K : Inputs) :
    (finiteTags I).card+(finiteTags K \ finiteTags I).card=
      (finiteTags K).card+(finiteTags I \ finiteTags K).card := by
  have a := Finset.card_sdiff_add_card_inter (finiteTags I) (finiteTags K)
  have b := Finset.card_sdiff_add_card_inter (finiteTags K) (finiteTags I)
  rw [Finset.inter_comm] at b
  omega

theorem fits_after {oldSize nextSize pivot scratch count left right ticks losses : ℕ}
    (fit : oldSize≤capacity I d m)
    (size : (J).left.length+(J).right.length+1=I.left.length+I.right.length+L.length)
    (entry : pivot≤oldSize+5*L.length+scratch)
    (raw : nextSize+ticks+I.eventSet.card+5+scratch+(finiteTags (J) \ finiteTags I).card+left =
      pivot+count+3*(finiteTags (J) \ finiteTags I).card+right+(J).eventSet.card)
    (release_ : ticks+(finiteTags (J) \ finiteTags I).card=count+3*losses)
    (gone : losses=(finiteTags I \ finiteTags (J)).card)
    (patch : n+left=m+right) : nextSize≤capacity (J) d n := by
  have balance := tag_balance I (J)
  unfold capacity at *
  rw [fixed_source]
  omega

end Reclaim

end DCH.Merger.Physical.PaperReplace
