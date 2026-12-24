module

public import DCH.Merger.Machine.ReplaceStartCarry

/-! One traversal of the fixed chain allocates a guard for each
possible selected site. The address tape retains source order. This is
also the tape used by the station index. -/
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

def fixed (h : Storage) : List Cell → TimeM ℕ (Storage × List (Point × ℕ))
  | [] => do TimeM.tick 1; pure (h,[])
  | c::cs => do
    TimeM.tick 15
    let rest ← fixed h cs
    let i := EventPacket.fresh rest.1
    pure (rest.1.insert i (fun _ => .nil),(c.point,i)::rest.2)

structure Fixed (h k : Storage) (xs : List Cell) (fs : List (Point × ℕ)) : Prop where
  al : Allocated h k (fs.map Prod.snd)
  chain : fs.map Prod.fst=xs.map Cell.point
  idle : ∀i∈fs.map Prod.snd,read k i 0=some .nil

theorem fixed_spec (h : Storage) (xs : List Cell) :
    let run := fixed h xs
    run.time=15*xs.length+1 ∧ Fixed h run.ret.1 xs run.ret.2 := by
  induction xs with
  | nil => exact ⟨rfl,.nil,rfl,fun _ m => by cases m⟩
  | cons x xs ih =>
    obtain ⟨time,a⟩ := ih
    let r := (fixed h xs).ret
    let i := EventPacket.fresh r.1
    let k := r.1.insert i (fun _ => .nil)
    have step : Allocated r.1 k [i] := .push .nil _ _ (EventPacket.absent _)
    rw [fixed]
    simp only [TimeM.time_bind,TimeM.time_tick,TimeM.time_pure,TimeM.ret_bind,TimeM.ret_pure,
      List.length_cons,time]
    refine ⟨by omega,append_allocations a.al step,congrArg (List.cons x.point) a.chain,?_⟩
    intro j m
    rcases List.mem_cons.mp m with rfl|n
    · simp [FingerTree.Code.read]
    · exact allocated_read step (a.idle _ n)

def selected (fs : List (Point × ℕ)) (q : Point) :=
  if hit : ∃i,(q,i)∈fs then hit.choose else 0

structure Choices (I : Inputs) (d : Bool) (fs : List (Point × ℕ)) : Prop where
  points : fs.map Prod.fst=I.side (!d)
  first : (fs.map Prod.fst).Nodup
  last : (fs.map Prod.snd).Nodup

theorem canon (ok : I.Legal) (d : Bool) : (I.side d).Nodup := by
  have c := upperChain_increasing (I.side d).toFinset
  exact (ok.side_canonical d) ▸ c.imp (fun h eq => h.ne (congrArg Prod.fst eq))

theorem Fixed.chosen (f : Fixed h k (u.source (!d)) fs) (a : base_) : Choices I d fs := by
  have p := f.chain.trans (a.primary.points (!d))
  exact ⟨p,p ▸ canon a.legal (!d),f.al.nodup⟩

theorem Choices.known (t : Choices I d fs) (seen : (q,i)∈fs) : selected fs q=i := by
  unfold selected
  split
  next e =>
    have same := (List.nodup_map_iff_inj_on (List.Nodup.of_map _ t.first)).mp
      t.first _ e.choose_spec _ seen rfl
    exact (Prod.mk.inj same).2
  next no => exact (no ⟨i,seen⟩).elim

theorem Choices.present (t : Choices I d fs) (m : q∈(I.side (!d)).toFinset) :
    (q,selected fs q)∈fs := by
  rw [List.mem_toFinset,←t.points] at m
  obtain ⟨⟨q,i⟩,seen,rfl⟩ := List.mem_map.mp m
  rw [t.known seen]
  exact seen

theorem Choices.unique (t : Choices I d fs) {p : Point}
    (m : q∈(I.side (!d)).toFinset) (n : p∈(I.side (!d)).toFinset)
    (eq : selected fs q=selected fs p) : q=p :=
  (Prod.mk.inj ((List.nodup_map_iff_inj_on (List.Nodup.of_map _ t.last)).mp t.last _
    (t.present m) _ (t.present n) eq)).1

theorem Choices.count (t : Choices I d fs) : fs.length=(I.side (!d)).toFinset.card := by
  rw [←t.points,List.toFinset_card_of_nodup t.first,List.length_map]

end Catalog

end Startup

end DCH.Merger.Physical.PaperReplace
