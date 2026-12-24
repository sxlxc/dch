module

public import DCH.Merger.Machine.ReplaceStartBook

/-! Resolve the next selected guard by dropping a prefix of the
ordered guard tape. The remainder keeps every future query, and the
visits telescope against the length of this tape. -/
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

open Source
open Source.Layout (Crossing)
open Reclaim (Keeps)
namespace Catalog
variable {I : Inputs} {d g : Bool} {h k b : Storage} {i j : ℕ} {ids : List ℕ} {u : Layout}
  {addr : Tagged→ℕ} {cs : List Crossing} {c : Crossing} {q : Point} {dir : ℕ}

variable {rs : List Record} {r : Record} {z : Tagged} {m : Storage}

local notation "base_" => Anchor u I dir addr h
local notation "row_" => ArchiveRow h I u.owned u.room dir addr
local notation "stations_" => ((fun q => u.room q true) '' (I.points : Set Point))

variable {fs : List (Point × ℕ)} {xs : List Cell}

local notation "book_" => Book u I d dir addr h rs fs
local notation "key_" g:max y:max => guardOf g (selected fs) (ownerMap rs) y
local notation "side_" => List.toFinset (Inputs.side I (!d))
variable {y z' : SiteKey} {f : Bool}

variable {ks : List SiteKey} {ys : List (Point × ℕ)} {es : List Record}

def seek (q : Point) : List (Point × ℕ) → TimeM ℕ (Option ℕ × List (Point × ℕ))
  | [] => do TimeM.tick 1; pure (none,[])
  | (p,i)::xs => do
    TimeM.tick 8
    if p=q then pure (some i,xs) else seek q xs

theorem seek_time (q : Point) (ys : List (Point × ℕ)) :
    (seek q ys).time+8*(seek q ys).ret.2.length≤8*ys.length+1 := by
  induction ys with
  | nil => exact le_rfl
  | cons e es ih =>
    obtain ⟨p,i⟩ := e
    rw [seek]
    by_cases eq : p=q <;>
      simp only [TimeM.time_bind,TimeM.ret_bind,TimeM.time_tick,eq,↓reduceIte,TimeM.time_pure,
        TimeM.ret_pure,List.length_cons] <;> omega

def Ascending (ys : List (Point × ℕ)) := ys.Pairwise (fun a b => a.1.1<b.1.1)

theorem Choices.increasing (t : Choices I d fs) (legal : I.Legal) : Ascending fs := by
  have inc : (fs.map Prod.fst).Pairwise (fun p q => p.1<q.1) := by
    rw [t.points,legal.side_canonical]
    exact upperChain_increasing _
  exact (List.pairwise_map (R:=fun p q : Point => p.1<q.1)).mp inc

theorem seek_hit (order : Ascending ys) (hit : (q,i)∈ys) :
    (seek q ys).ret.1=some i ∧ Ascending (seek q ys).ret.2 ∧
      ∀p j,(p,j)∈ys → q.1<p.1 → (p,j)∈(seek q ys).ret.2 := by
  induction ys with
  | nil => cases hit
  | cons a xs ih =>
    obtain ⟨p,l⟩ := a
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp order
    rcases List.mem_cons.mp hit with h|h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      rw [seek]
      simp only [TimeM.ret_bind,TimeM.ret_pure,↓reduceIte]
      refine ⟨trivial,rest,?_⟩
      intro v j mv lt
      rcases List.mem_cons.mp mv with eq|m
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact (lt_irrefl _ lt).elim
      · exact m
    · have lt : p.1<q.1 := first _ h
      have ne : p≠q := fun e => lt.ne (congrArg Prod.fst e)
      obtain ⟨top,inc,all_⟩ := ih rest h
      rw [seek]
      simp only [TimeM.ret_bind,ne,↓reduceIte]
      refine ⟨top,inc,?_⟩
      intro v j mv more
      rcases List.mem_cons.mp mv with eq|m
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact (lt.asymm more).elim
      · exact all_ _ _ m more

end Catalog

end Startup

end DCH.Merger.Physical.PaperReplace
