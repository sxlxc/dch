module

public import DCH.Merger.InitialProgram
public import DCH.Merger.Machine.ReplaceStartRays

/-! One pass over the slab descriptors enumerates exactly the public
events. The projection is strictly ordered, so the next pass can join
it with the union hull without a dictionary search. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean
open Exchange Seeding
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

namespace Startup

variable {G K : Finset Shortcut} {tab : CandidateTable (I.side (!d)).toFinset}
  {other : CandidateTable (I.side d).toFinset}
  {a b : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G}
  {s : Sites tab a b} {r : Opposite (K:=K) other s.bands}
local notation "N" => I.left.length+I.right.length

variable {e f : EdgeEquality (I.side (!d)).toFinset (I.side d).toFinset G}
    {x y : EdgeEquality (I.side d).toFinset (I.side (!d)).toFinset K}
    {ss : Sites tab (.equality e) (.equality f)}
    {rr : Opposite (K:=K) other ss.bands}

def crossings {U W : Finset Point} : List (SiteEnd U W G) → TimeM ℕ (List (EdgeEquality U W G))
  | [] => do
    TimeM.tick 1
    pure []
  | v::vs => do
    TimeM.tick 6
    let more ← crossings vs
    pure (siteContact v ++ more)

theorem projected {U W : Finset Point} (vs : List (SiteEnd U W G)) :
    (crossings vs).ret=vs.flatMap siteContact ∧ (crossings vs).time=6*vs.length+1 := by
  induction vs with
  | nil => exact ⟨rfl,rfl⟩
  | cons v vs ih =>
    rw [crossings]
    simp only [TimeM.time_bind,TimeM.time_tick,TimeM.time_pure,TimeM.ret_bind,TimeM.ret_pure,
      List.flatMap_cons,List.length_cons,ih.1,ih.2]
    exact ⟨trivial,by omega⟩

theorem ordered (s : Sites tab a b) :
    ((crossings (a::s.records)).ret).Pairwise (fun i j => i.point.1<j.point.1) := by
  rw [(projected _).1]
  apply List.pairwise_flatMap.mpr
  refine ⟨fun z _ => by cases z <;> simp [siteContact],?_⟩
  apply s.sorted_entries.imp
  intro p q before i mi j mj
  have hit {w : SiteEnd S V G} {k} (m : k∈siteContact w) : w=.equality k := by
    cases w with
    | selected => cases m
    | equality e => exact congrArg SiteEnd.equality (List.mem_singleton.mp m).symm
  rw [hit mi,hit mj] at before
  exact before.1

theorem tags (ok : Exchange.Ready s r) (legal : I.Legal)
    (gp : GeneralPosition I.points) (ex : exclusive I) :
    ((crossings (a::s.records)).ret.map (fun k => finiteTag k.point)).toFinset=I.eventSet := by
  obtain ⟨e,f,x,y,rfl,rfl,w,all_,_⟩ := ok.boundaries
  have project {α β : Type} [DecidableEq α] [DecidableEq β] (L : List α) (f : α→β) :
      (L.map f).toFinset=L.toFinset.image f := by
    ext z
    simp only [List.mem_toFinset,List.mem_map,Finset.mem_image]
  rw [(projected _).1,project]
  change s.equalities.image (fun k => finiteTag k.point)=_
  ext z
  constructor
  · intro m
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨one,two⟩ := w.domains _ (all_ i)
    refine (finite_member legal gp ex d (z:=finiteTag i.point) rfl).mpr ?_
    exact ⟨((upperHull_iff_graph_or_ray _).mp i.front).resolve_right (fun ray => ray.2.1 one),
      ((upperHull_iff_graph_or_ray _).mp ((front_unchanged w.front i.inner).mp i.facing)).resolve_right
        (fun ray => ray.2.1 two)⟩
  · intro m
    have tag : z.tag=.finite := (Finset.mem_filter.mp ((finite (I:=I) (d:=d) ok legal).symm ▸ m :
      z∈finiteTags I)).2
    obtain ⟨l,h⟩ := (finite_member legal gp ex d tag).mp m
    obtain ⟨sa,ra⟩ := (graph_roof (upperChain_increasing S) _).mp l
    obtain ⟨sb,rb⟩ := (graph_roof (upperChain_increasing V) _).mp h
    obtain ⟨g,mg,eq⟩ := meeting_gate w.gp w.dis sa sb (ra.symm.trans rb)
    have pos := gate_range w all_ g mg
    rw [eq] at pos
    have cover := (s.front_index w.forward w.width w.gp w.dis w.front w.domains (z:=z.point) pos).mpr
      ⟨(upperHull_iff_graph_or_ray _).mpr (.inl l),(upperHull_iff_graph_or_ray _).mpr (.inl h)⟩
    obtain ⟨i,mi,same⟩ := Finset.mem_image.mp cover
    exact Finset.mem_image.mpr ⟨i,mi,by unfold finiteTag; rw [same,←tag]⟩

end Startup

end DCH.Merger.Physical.PaperReplace
