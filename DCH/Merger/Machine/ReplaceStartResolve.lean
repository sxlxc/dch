module

public import DCH.Merger.Machine.ReplaceStartTake

/-! Resolve site names without an associative lookup. A selected
vertex advances the fixed cursor. A crossing consumes the next record
of the stream that was used to allocate the incident bridge. -/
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

def position : SiteKey → Point
  | .inl p | .inr p => p

def port (d : Bool) (fs : List (Point × ℕ)) (rs : List Record) : SiteKey → EndPort
  | .inl q => ⟨selected fs q,.nil,.nil⟩
  | .inr q => ⟨(ownerMap rs q).cell d,.ptr (ownerMap rs q).publicId,.ptr (faceMap rs d q).addr⟩

def ports (d : Bool) (ys : List (Point × ℕ)) (es : List Record) : List SiteKey → TimeM ℕ (List EndPort)
  | [] => do TimeM.tick 1; pure []
  | .inl q::ks => do
    TimeM.tick 15
    let hit ← seek q ys
    let rest ← ports d hit.2 es ks
    pure (⟨hit.1.getD 0,.nil,.nil⟩::rest)
  | .inr _::ks => do
    TimeM.tick 15
    match es with
    | [] => pure []
    | r::rs => do
      let rest ← ports d ys rs ks
      pure (⟨r.owner.cell d,.ptr r.event.id,.ptr r.face⟩::rest)

theorem ports_time (d : Bool) (ys : List (Point × ℕ)) (es : List Record) (ks : List SiteKey) :
    (ports d ys es ks).time≤16*ks.length+8*ys.length+1 := by
  induction ks generalizing ys es with
  | nil => change 1≤_; omega
  | cons k ks ih =>
    cases k with
    | inl q =>
      have cost := seek_time q ys
      have later := ih (seek q ys).ret.2 es
      rw [ports]
      simp only [TimeM.time_bind,TimeM.time_tick,TimeM.time_pure,List.length_cons]
      omega
    | inr q =>
      cases es with
      | nil =>
        change 15+0≤_
        rw [List.length_cons]
        omega
      | cons r rs =>
        have later := ih ys rs
        rw [ports]
        simp only [TimeM.time_bind,TimeM.time_tick,TimeM.time_pure,List.length_cons]
        omega

theorem resolve (p : Records u I addr rs) (d : Bool) (fs : List (Point × ℕ))
    (order : ks.Pairwise (fun a b => (position a).1<(position b).1))
    (increasing : Ascending ys) (sub : es⊆rs)
    (marked : ∀q,Sum.inl q∈ks → (q,selected fs q)∈ys)
    (seen : es.map Record.point=ks.filterMap crossingOf) :
    (ports d ys es ks).ret=ks.map (port d fs rs) := by
  induction ks generalizing ys es with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp order
    cases k with
    | inl q =>
      obtain ⟨hit,more,above⟩ := seek_hit increasing (marked q List.mem_cons_self)
      have other := ih rest more sub
        (fun x m => above x _ (marked _ (.tail _ m)) (first (.inl x) m)) seen
      rw [ports]
      simp only [TimeM.ret_bind,TimeM.ret_pure,hit,other,List.map_cons]
      rfl
    | inr q =>
      simp only [List.filterMap_cons,crossingOf] at seen
      cases es with
      | nil => cases seen
      | cons r es =>
        obtain ⟨rfl,tail⟩ := List.cons.inj seen
        have m := sub List.mem_cons_self
        have other := ih rest increasing (fun _ b => sub (.tail _ b))
          (fun x hx => marked x (.tail _ hx)) tail
        rw [ports]
        simp only [TimeM.ret_bind,TimeM.ret_pure,other,List.map_cons,port,p.pair m,p.face m]
        rfl

end Catalog

end Startup

end DCH.Merger.Physical.PaperReplace
