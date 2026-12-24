module

public import DCH.IntervalTree.SymbolicReport
public import DCH.IntervalTree.MixedBudget
import Mathlib.Tactic

/-! Whole online secondary transactions on symbolic histories. They use
the supplied secondaries on the original point payloads, while each tree
test reads the sparse historical boundary representation. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic
open Perturb Cslib.Algorithms.Lean BTree Parametric Filter
open scoped Classical

variable {H : Type} {D : ℕ→ℕ}

abbrev Edit := ℕ × Option Target

def editReal (tag : Point→ℕ) (η : ℝ) (x : Edit) : Maintenance.Edit :=
  (x.1,x.2.map (Target.real tag η))

def writeAll (hp : VerticalHeap H D) (point : ℕ→Point) (exp : Point→ℕ) :=
  walk (fun s (e : Edit) => write hp point exp s e.1 e.2)

theorem writeAll_real (hp : VerticalHeap H D) (point : ℕ→Point) (tag : Point→ℕ) (s : Mutable H) (xs : List Edit) :
    let z := writeAll hp point (powers tag) s xs
    priced z ∧ ∀ᶠ η in PositiveLimit, Maintenance.writeAll hp point (s.real tag η) (xs.map (editReal tag η)) =
      z.ret.specialize (Mutable.real tag η) := by
  have eq (m : Maintenance.Mutable H) (ls : List Maintenance.Edit) : Maintenance.writeAll hp point m ls =
      realWalk (fun m (x : Maintenance.Edit) => Maintenance.write hp point m x.1 x.2) m ls := by
    induction ls generalizing m with
    | nil => rfl
    | cons e ls ih => cases e; simp [Maintenance.writeAll,realWalk,ih]
  simpa only [eq,writeAll] using walk_real (fun η => Mutable.real tag η) (editReal tag)
    (fun m (x : Edit) => write hp point (powers tag) m x.1 x.2)
    (fun _ m (x : Maintenance.Edit) => Maintenance.write hp point m x.1 x.2) s xs (fun a x _ => write_real hp point tag a x.1 x.2)

def blockEdits (ticket : Point→ℕ) (r : Report) (u : ℕ) : List Edit :=
  r.arcs.map (fun a => (ticket a.point,some ⟨(r.lo,r.hi),⟨u,a.lo,a.hi⟩⟩))

def Report.Tickets (v : Point→Point) (getId ticket : Point→ℕ) (r : Report) :=
  ∀ a ∈ r.arcs, getId (v a.point) = ticket a.point

theorem Report.range_extents (tag : Point→ℕ) (η : ℝ) (v : Point→Point) (r : Report) (ok : r.Ordered tag η) :
    (r.real v tag η).range.lo = r.lo.raw tag η ∧ (r.real v tag η).range.hi = r.hi.raw tag η :=
  ⟨min_eq_left ok,rfl⟩

theorem blockEdits_real (tag : Point→ℕ) (η : ℝ) (v : Point→Point) (ticket getId : Point→ℕ)
    (r : Report) (u : ℕ) (ord : r.Ordered tag η) (ids : r.Tickets v getId ticket) :
    Maintenance.blockEdits getId (r.real v tag η).range u (r.real v tag η).arcs =
      (blockEdits ticket r u).map (editReal tag η) := by
  obtain ⟨lo,hi⟩ := r.range_extents tag η v ord
  simp only [Maintenance.blockEdits,blockEdits,lo,hi,Leaf.encode_raw,show (r.real v tag η).arcs=r.arcs.map (Arc.real v tag η) from rfl,List.map_map]
  apply List.map_congr_left; intro a ha
  simp [Arc.real,editReal,Target.real,Placement.real,ids a ha]

def writeChunk (hp : VerticalHeap H D) (point : ℕ→Point) (exp : Point→ℕ) (ticket : Point→ℕ)
    (s : Mutable H) (r : Report) : Run (Mutable H) :=
  let home := location exp s r.lo r.hi
  match home.ret.data with
  | none => ⟨⟨s,home.ret.clock+1⟩,home.time+1⟩
  | some u =>
    let edits := writeAll hp point exp s (blockEdits ticket r u)
    ⟨⟨edits.ret.data,home.ret.clock+3*r.arcs.length+edits.ret.clock+1⟩,home.time+3*r.arcs.length+edits.time+1⟩

theorem writeChunk_real (hp : VerticalHeap H D) (point : ℕ→Point) (tag ticket : Point→ℕ)
    (v : ℝ→Point→Point) (getId : ℝ→Point→ℕ) (s : Mutable H) (r : Report)
    (good : ∀ᶠ η in PositiveLimit, r.Ordered tag η ∧ r.Tickets (v η) (getId η) ticket) :
    let z := writeChunk hp point (powers tag) ticket s r
    priced z ∧ ∀ᶠ η in PositiveLimit, Maintenance.writeChunk hp point (getId η) (s.real tag η)
      (r.real (v η) tag η).range (r.real (v η) tag η).arcs = z.ret.specialize (Mutable.real tag η) := by
  let home := location (powers tag) s r.lo r.hi
  obtain ⟨price,same⟩ := location_real tag s r.lo r.hi
  change home.time≤multiplier*home.ret.clock at price
  cases hu : home.ret.data with
  | none =>
    constructor
    · simp only [writeChunk,show location (powers tag) s r.lo r.hi=home from rfl,hu,priced,Nat.mul_add,Nat.mul_one]
      have := multiplier_pos; omega
    filter_upwards [same,good] with η loc ⟨ord,_⟩
    have ⟨lo,hi⟩ := r.range_extents tag η (v η) ord
    change _ = home.ret.specialize id at loc
    simp only [Maintenance.writeChunk,lo,hi,Leaf.encode_raw,loc,Measured.specialize,id_eq,hu,writeChunk,
      show location (powers tag) s r.lo r.hi=home from rfl]
  | some u =>
    obtain ⟨et,es⟩ := writeAll_real hp point tag s (blockEdits ticket r u)
    constructor
    · simp only [writeChunk,show location (powers tag) s r.lo r.hi=home from rfl,hu,priced,Nat.mul_add,Nat.mul_one]
      have := multiplier_pos
      have pp := unit_price (3*r.arcs.length)
      change _≤multiplier*_ at et
      omega
    filter_upwards [same,good,es] with η loc ⟨ord,ids⟩ step
    have ⟨lo,hi⟩ := r.range_extents tag η (v η) ord
    change _ = home.ret.specialize id at loc
    simp only [Maintenance.writeChunk,lo,hi,Leaf.encode_raw,loc,Measured.specialize,id_eq,hu,
      blockEdits_real tag η (v η) ticket (getId η) r u ord ids,step,writeChunk,
      show location (powers tag) s r.lo r.hi=home from rfl,show (r.real (v η) tag η).arcs.length=r.arcs.length from List.length_map ..]

def endpoints (rs : List Report) := rs.flatMap (fun r => [r.lo,r.hi])
def retired (rows : List ℕ) : List Edit := rows.map (fun i => (i,none))

theorem endpoints_real (tag : Point→ℕ) (η : ℝ) (v : Point→Point) (rs : List Report)
    (ordered : ∀ r ∈ rs, r.Ordered tag η) :
    Maintenance.endpointStream (rs.map (Report.real v tag η)) = (endpoints rs).map (fun x => x.value tag η) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨lo,hi⟩ := r.range_extents tag η v (ordered _ List.mem_cons_self)
    have tail := ih (fun a ha => ordered a (List.mem_cons_of_mem _ ha))
    simp only [List.map_cons,Maintenance.endpointStream,List.flatMap_cons,lo,hi,Leaf.encode_raw,List.cons_append,
      List.nil_append,endpoints]
    exact congrArg (_::_::·) tail

theorem retired_real (tag : Point→ℕ) (η : ℝ) (xs : List ℕ) :
    (retired xs).map (editReal tag η) = Maintenance.retiredRows xs := by
  simp [retired,editReal,Maintenance.retiredRows,Function.comp_def]

def transact (hp : VerticalHeap H D) (point : ℕ→Point) (exp ticket : Point→ℕ) (g : ℕ) (s : Mutable H)
    (gone : List ℕ) (rs : List Report) : Run (Mutable H) :=
  let first := keys hp point exp g s (endpoints rs)
  let removed := writeAll hp point exp first.ret.data (retired gone)
  let last := walk (writeChunk hp point exp ticket) removed.ret.data rs
  let overhead := 4*rs.length+gone.length+3
  ⟨⟨last.ret.data,first.ret.clock+removed.ret.clock+last.ret.clock+overhead⟩,first.time+removed.time+last.time+overhead⟩

theorem transact_real (hp : VerticalHeap H D) (point : ℕ→Point) (tag ticket : Point→ℕ)
    (v : ℝ→Point→Point) (getId : ℝ→Point→ℕ) (g : ℕ) (s : Mutable H) (gone : List ℕ) (rs : List Report)
    (good : ∀ r ∈ rs, ∀ᶠ η in PositiveLimit, r.Ordered tag η ∧ r.Tickets (v η) (getId η) ticket) :
    let z := transact hp point (powers tag) ticket g s gone rs
    priced z ∧ ∀ᶠ η in PositiveLimit, Maintenance.transact hp point (getId η) g (s.real tag η)
      gone (rs.map (fun r => r.real (v η) tag η)) = z.ret.specialize (Mutable.real tag η) := by
  let first := keys hp point (powers tag) g s (endpoints rs)
  let rm := writeAll hp point (powers tag) first.ret.data (retired gone)
  let tail := walk (writeChunk hp point (powers tag) ticket) rm.ret.data rs
  have spec := walk_real (fun η => Mutable.real tag η) (fun η => Report.real (v η) tag η)
    (writeChunk hp point (powers tag) ticket) (fun η m r => Maintenance.writeChunk hp point (getId η) m r.range r.arcs)
    rm.ret.data rs (fun a r hr => writeChunk_real hp point tag ticket v getId a r (good r hr))
  obtain ⟨lc,ls⟩ := spec
  obtain ⟨fc,fs⟩ := keys_real hp point tag g s (endpoints rs)
  obtain ⟨rc,rsp⟩ := writeAll_real hp point tag first.ret.data (retired gone)
  constructor
  · have c := add_price fc rc (unit_price 0)
    simp only [Nat.add_zero] at c
    exact add_price c lc (unit_price _)
  have reports (η : ℝ) (m : Maintenance.Mutable H) (rr : List Maintenance.Payload) : Maintenance.writeReports hp point (getId η) m rr =
      realWalk (fun n r => Maintenance.writeChunk hp point (getId η) n r.range r.arcs) m rr := by
    induction rr generalizing m with | nil => rfl | cons r rr ih => simp [Maintenance.writeReports,realWalk,ih]
  have all_ : ∀ᶠ η in PositiveLimit, ∀ r ∈ rs, r.Ordered tag η := by
    have h : ∀ᶠ η in PositiveLimit, ∀ r ∈ rs.toFinset, r.Ordered tag η := (eventually_all_finset _).mpr (fun r hr => (good r (List.mem_toFinset.mp hr)).mono fun _ h => h.1)
    simpa using h
  filter_upwards [all_,ls,fs,rsp] with η ord l f rem
  change _ = first.ret.specialize (Mutable.real tag η) at f
  rw [retired_real] at rem; change _=rm.ret.specialize _ at rem; change _=tail.ret.specialize _ at l
  simp only [Maintenance.transact,endpoints_real tag η (v η) rs ord,f,Measured.specialize,rem,reports,l,List.length_map]
  congr 1
  change _=first.ret.clock+rm.ret.clock+tail.ret.clock+(4*rs.length+gone.length+3)
  omega

end DCH.IntervalTree.Sentinels.Symbolic
