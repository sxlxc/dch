module

public import DCH.IntervalTree.SymbolicWrite
import Mathlib.Tactic

/-! Keep the input records of every historical crossing when a primary
emits a chunk. The symbolic report specializes to the actual ordinary
report, including the original endpoints of each individual line arc. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic
open Perturb Cslib.Algorithms.Lean BTree Parametric Filter Envelope
open scoped Classical

def edge (l r : Point) : Leaf :=
  if h : l.1<r.1 then .crossing ⟨l,r,h⟩
  else if h : r.1<l.1 then .crossing ⟨r,l,h⟩ else .zero

theorem edge_raw (l r : Point) (tag : Point→ℕ) (η : ℝ) :
    (edge l r).raw tag η = edgeSlope (lift (serialError tag) η l) (lift (serialError tag) η r) := by
  unfold edge
  split
  · rfl
  split
  · simp only [Leaf.raw,HistoricalKey.Edge.value,EReal.coe_eq_coe_iff]
    unfold edgeSlope
    rw [←neg_sub (lift (serialError tag) η r).2 (lift (serialError tag) η l).2,
      ←neg_sub (lift (serialError tag) η r).1 (lift (serialError tag) η l).1,neg_div_neg_eq]
  · rename_i nl
    have eq : l.1=r.1 := le_antisymm (le_of_not_gt nl) (le_of_not_gt (by assumption))
    simp [Leaf.raw,edgeSlope,lift,eq]

def lower (p : Point) : Option Point → Leaf | none => .bottom | some q => edge p q
def upper (p : Point) : Option Point → Leaf | none => .top | some q => edge q p

theorem lower_raw (tag : Point→ℕ) (η : ℝ) (p : Point) (q : Option Point) :
    (lower p q).raw tag η = lowerEnd (lift (serialError tag) η p) (q.map (lift (serialError tag) η)) := by
  cases q with | none => rfl | some q => exact edge_raw p q tag η

theorem upper_raw (tag : Point→ℕ) (η : ℝ) (p : Point) (q : Option Point) :
    (upper p q).raw tag η = upperEnd (lift (serialError tag) η p) (q.map (lift (serialError tag) η)) := by
  cases q with | none => rfl | some q => exact edge_raw q p tag η

structure Arc where
  point : Point
  lo : Leaf
  hi : Leaf

def Arc.real (v : Point→Point) (tag : Point→ℕ) (η : ℝ) (a : Arc) : IntervalTree.Arc :=
  ⟨v a.point,a.lo.raw tag η,a.hi.raw tag η⟩

def arcStream (prev next : Option Point) : List Point → TimeM ℕ (List Arc)
  | [] => ⟨[],1⟩
  | p::xs =>
    let z := arcStream (some p) next xs
    ⟨⟨p,lower p (xs.head?.or next),upper p prev⟩::z.ret,z.time+12⟩

theorem arcStream_real (tag : Point→ℕ) (η : ℝ) (prev next : Option Point) (xs : List Point) :
    let v := lift (serialError tag) η
    let z := arcStream prev next xs
    let real := IntervalTree.arcStream (prev.map v) (next.map v) (xs.map v)
    z.ret.map (Arc.real v tag η)=real.ret ∧ z.time ≤ 2*real.time := by
  let v := lift (serialError tag) η
  induction xs generalizing prev with
  | nil => exact ⟨rfl,by change 1 ≤ 2*1; decide⟩
  | cons p xs ih =>
    have ⟨eq,tm⟩ := ih (some p)
    have opt : (xs.map v).head?.or (next.map v) = (xs.head?.or next).map v := by cases xs <;> rfl
    change _ = _ ∧ (arcStream (some p) next xs).time+12 ≤ 2*((IntervalTree.arcStream (some (v p)) (next.map v) (xs.map v)).time+8)
    refine ⟨?_,by change _ ≤ 2*(IntervalTree.arcStream (some (v p)) (next.map v) (xs.map v)).time at tm; omega⟩
    simp only [List.map_cons,arcStream,IntervalTree.arcStream,Arc.real,lower_raw,upper_raw]
    change _ :: _ = (⟨_,lowerEnd _ ((xs.map v).head?.or (next.map v)),_⟩ : IntervalTree.Arc) :: _
    rw [opt]
    exact congrArg (_::·) eq

structure Report where
  points : List Point
  lo : Leaf
  hi : Leaf
  arcs : List Arc

def Report.real (v : Point→Point) (tag : Point→ℕ) (η : ℝ) (r : Report) : Maintenance.Payload :=
  ⟨⟨r.points.map v,r.lo.raw tag η,r.hi.raw tag η⟩,r.arcs.map (Arc.real v tag η)⟩

def describe (prev next : Option Point) : List (List Point) → TimeM ℕ (List Report)
  | [] => ⟨[],1⟩
  | []::xs => let z := describe prev next xs; ⟨z.ret,z.time+1⟩
  | (p::ps)::xs =>
    let tail := (p::ps).getLastD p
    let right := (xs.head?.bind List.head?).or next
    let arcs := arcStream prev right (p::ps)
    let rest := describe (some tail) next xs
    ⟨⟨p::ps,lower tail right,upper p prev,arcs.ret⟩::rest.ret,arcs.time+rest.time+ps.length+12⟩

theorem describe_real (tag : Point→ℕ) (η : ℝ) (prev next : Option Point) (cs : List (List Point)) :
    let v := lift (serialError tag) η
    let z := describe prev next cs
    let real := Maintenance.describe (prev.map v) (next.map v) (cs.map (List.map v))
    z.ret.map (Report.real v tag η)=real.ret ∧ z.time ≤ 2*real.time := by
  let v := lift (serialError tag) η
  induction cs generalizing prev with
  | nil => exact ⟨rfl,by change 1 ≤ 2*1; decide⟩
  | cons c cs ih =>
    cases c with
    | nil =>
      obtain ⟨eq,tm⟩ := ih prev
      exact ⟨eq,by change _+1≤2*(_+1); omega⟩
    | cons p ps =>
      let right := (cs.head?.bind List.head?).or next
      let tail := (p::ps).getLastD p
      have end_ : ((p::ps).map v).getLastD (v p) = v tail := by rw [List.getLastD_map]
      have start_ : ((cs.map (List.map v)).head?.bind List.head?).or (next.map v) = right.map v := by
        cases cs with
        | nil => rfl
        | cons c cs => cases c <;> rfl
      obtain ⟨a,at_⟩ := arcStream_real tag η prev right (p::ps)
      obtain ⟨r,rt⟩ := ih (some tail)
      change (arcStream prev right (p::ps)).ret.map (Arc.real v tag η) = _ at a
      change (describe (some tail) next cs).ret.map (Report.real v tag η) = _ at r
      change (arcStream prev right (p::ps)).time ≤ 2*(IntervalTree.arcStream (prev.map v) (right.map v) ((p::ps).map v)).time at at_
      change (describe (some tail) next cs).time ≤ 2*(Maintenance.describe (some (v tail)) (next.map v) (cs.map (List.map v))).time at rt
      change _ = (Maintenance.describe (prev.map v) (next.map v) (((p::ps)::cs).map (List.map v))).ret ∧
        _ ≤ 2*(Maintenance.describe (prev.map v) (next.map v) (((p::ps)::cs).map (List.map v))).time
      simp only [List.map_cons,describe,Maintenance.describe,List.length_map]
      change ((Report.real v tag η ⟨p::ps,lower tail right,upper p prev,(arcStream prev right (p::ps)).ret⟩) :: _) = _ ∧ _
      change (v p::ps.map v).getLastD (v p) = _ at end_
      rw [end_,start_]
      refine ⟨?_,?_⟩
      · simp only [Report.real,lower_raw,upper_raw,List.map_cons,a]; exact congrArg (_::·) r
      · change (arcStream prev right (p::ps)).time+(describe (some tail) next cs).time+ps.length+12 ≤
          2*((IntervalTree.arcStream (prev.map v) (right.map v) ((p::ps).map v)).time+
            (Maintenance.describe (some (v tail)) (next.map v) (cs.map (List.map v))).time+ps.length+8)
        omega

def Report.Ordered (tag : Point→ℕ) (η : ℝ) (r : Report) := r.lo.raw tag η ≤ r.hi.raw tag η

/-- One specialization realizes the strict chain of every current or
historical block and the pair-separated packing keys. For any valid
reported window, its bounds are consequently ordered. -/
theorem describe_ordered (S : Finset Point) (tag : Point→ℕ) (ht : Set.InjOn tag S) :
    ∀ᶠ η in PositiveLimit, PairSeparated (↑(S.image (lift (serialError tag) η)) : Set Point) ∧
      ∀ B ⊆ S, ∀ (pre post : List Point) (cs : List (List Point)), UpperChain B=pre++cs.flatten++post →
        (∀ c ∈ cs, c≠[]) → ∀ r ∈ (describe pre.getLast? post.head? cs).ret, r.Ordered tag η := by
  have chains := upperChain_lift S (serialError tag) (fun p _ => serialError_tendsto tag p)
  filter_upwards [lifted_pair_separation S tag ht,chains] with η keys all_
  refine ⟨keys,?_⟩
  intro B sub pre post cs seq nz r hr
  let v := lift (serialError tag) η
  have eq : UpperChain (B.image v) = pre.map v ++ (cs.map (List.map v)).flatten ++ post.map v := by
    rw [all_ B sub,seq]; simp [List.map_flatten,v]
  have nonempty (c : List Point) (hc : c ∈ cs.map (List.map v)) : c≠[] := by
    obtain ⟨k,m,rfl⟩ := List.mem_map.mp hc; simpa using nz k m
  have spec := Maintenance.describe_ok (pre.map v) (post.map v) _ _ eq nonempty
  have aligned := (describe_real tag η pre.getLast? post.head? cs).1
  change _ = (Maintenance.describe (pre.getLast?.map v) (post.head?.map v) (cs.map (List.map v))).ret at aligned
  have mem := List.mem_map_of_mem (f := Report.real v tag η) hr
  rw [aligned,←List.getLast?_map,←List.head?_map] at mem
  exact (spec.2.1 _ mem).shape.1.le

end DCH.IntervalTree.Sentinels.Symbolic
