module

public import DCH.Parametric.ResidentCommands
import Mathlib.Tactic

/-! Dispatch one linked redistribution command through a stable page header. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.ResidentCommands
open PointerMachine HeapFrame Merger.Physical.BridgeCode
open Incremental.ResidentBase (Image legal edited editCost)
open ResidentFleet
open scoped Classical

structure Step (s t : Mem) (D : Finset ℕ) (m b : ℕ→Slot) (c : Command) (cs : List Command) (k : ℕ) : Prop where
  run : body.Runs s t k (s.size+7+6*(m c.resident).image.points.card)
  fleet : Rep t.heap D b
  next : Ready t cs
  value : summary b=advance (summary m) c
  frame : ResidentFleet.Frame s.heap t.heap (region D m) (region D b)
  headers : ∀ j,(b j).header=(m j).header
  extents : sidecars s.heap t.heap D m
  charge : k+assets D b≤assets D m+SecondaryHeader.epochPrice c.erase (m c.resident).image.points.card+46

theorem body_runs {s : Mem} {D m c cs} (fleet : Rep s.heap D m) (ready : Ready s (c::cs))
    (list : ListAt s.heap (c::cs)) (here : c.resident∈D) (ok : legal c.erase c.point (m c.resident).image.points) :
    ∃ t b k,Step s t D m b c cs k := by
  let a := loaded s c cs
  have first := (fetch.sound 42 (fetch_exec ready.1 list)).1
  obtain ⟨u,w,k,run,next,value,_,keys,rows,published,charge⟩ := SecondaryHeader.epochEdit_runs
    (a.base (K:=4)) (fleet.slots c.resident here) c.erase c.point ok rfl rfl rfl
  let b := changed m c.resident w c.erase
  let z : Mem := u.extend (a.extra (K:=4))
  have call := (SecondaryHeader.epochEdit c.erase).bank_runs (a.extra (K:=4)) run
  rw [Store.extend_base] at call
  change ((SecondaryHeader.epochEdit c.erase).bank 4).Runs a z k (a.size+7+6*(m c.resident).image.points.card) at call
  have flag : (Comparison.equal 40 42).target a=some c.erase := by
    cases eq : c.erase <;> simp [Comparison.target,a,loaded,Store.put,ready.2.1,tag,eq]
  have selected : choose.Runs a z (k+1) (max a.size (a.size+7+6*(m c.resident).image.points.card)) := by
    apply Routine.branch_runs flag
    cases eq : c.erase <;> simpa [eq] using call
  have h42 : z.reg 42=.nil := (Incremental.NeighborPayload.bank_high (K:=4) a u 42 (by decide)).trans ready.2.1
  have h39 : z.reg 39=front cs := (Incremental.NeighborPayload.bank_high (K:=4) a u 39 (by decide)).trans rfl
  have last := (mark.sound 42 (mark_exec z h42)).1
  have all_ := Routine.seq_runs 42 first (Routine.seq_runs 42 selected last)
  have f : ResidentFleet.Frame s.heap u.heap (SecondaryHeader.names (m c.resident).image (m c.resident).header)
      (SecondaryHeader.names w (m c.resident).header) := ⟨keys,rows⟩
  obtain ⟨arranged,outer⟩ := fleet.update here next f
  have paid := assets_update D m here w c.erase
  have peak : z.size≤s.size+7+6*(m c.resident).image.points.card := run.output_size
  have hdr (j) : (b j).header=(m j).header := by by_cases eq : j=c.resident <;> simp [b,changed,eq]
  refine ⟨marked z,b,k+16,⟨all_.mono (by change 10+1+((k+1)+1+2)≤_;omega)
    (by change max s.size (max (max s.size (s.size+7+6*_)) z.size)≤_;omega),
    arranged,⟨h39,h42,congrArg marker h39⟩,summary_changed m c w value,outer,hdr,?_,?_⟩⟩
  · intro j hj
    obtain ⟨row,rd,_⟩ := (fleet.slots j hj).header
    change (u.heap.lookup (m j).header).map _=_
    by_cases eq : j=c.resident
    · subst j
      rw [published _ rd,rd];rfl
    · have member : (m j).header∈(m j).region j := by simp [Slot.region,SecondaryHeader.names]
      have away := Finset.disjoint_left.mp (fleet.apart j hj c.resident here eq) member
      rw [f.rows _ (Finmap.mem_of_lookup_eq_some rd) (fun hx => away (Finset.mem_insert_of_mem hx))]
  · change k+16+assets D (changed m c.resident w c.erase)≤_
    omega

end DCH.Parametric.ResidentCommands
