module

public import DCH.Queries.Frames
import Mathlib.Tactic

/-! A bounded family of full-hull contact candidates. Each chart makes
two directed arbitrary-line queries and reconstructs the tied maximal faces
with one-sided vertical searches. The equality test discards spurious
candidates from infeasible arbitrary-line queries. -/

@[expose] public section
noncomputable section
namespace DCH.Primal
open IntervalTree Envelope Parametric Set Cslib.Algorithms.Lean

def chartSet (S : Finset Point) (k : Frame) (reverse : Bool) : Finset Point :=
  if reverse then (S.image k.apply).image reflectSlope else S.image k.apply

structure Oracles where
  vertical : Frame → Bool → ℝ → TimeM ℕ (Option Point)
  contact : Frame → Bool → Point → TimeM ℕ (Option Point)

structure Oracles.Valid (o : Oracles) (S : Finset Point) : Prop where
  vertical : ∀ k r t, DirectionalAnswer (chartSet S k r) t (o.vertical k r t).ret
  contact : ∀ k r q, (activity (chartSet S k r) q).Nonempty →
    BoundAnswer (chartSet S k r) q (o.contact k r q).ret

def Oracles.Budget (o : Oracles) (K : ℕ) : Prop :=
  (∀ k r t, (o.vertical k r t).time ≤ K) ∧ (∀ k r q, (o.contact k r q).time ≤ K)

def Oracles.face (o : Oracles) (k : Frame) := upperFaceQuery (o.vertical k false) (o.vertical k true)

theorem Oracles.face_correct {o S} (h : Oracles.Valid o S) (k : Frame) (t : ℝ) :
    match (o.face k t).ret with
    | none => S.image k.apply = ∅
    | some f => UpperFace (S.image k.apply) t f :=
  upperFaceQuery_correct _ _ (h.vertical k false) (h.vertical k true) t

def Oracles.slopes (o : Oracles) (k : Frame) (q : Point) : TimeM ℕ (List ℝ) := do
  let a ← o.contact k false q
  let b ← o.contact k true (reflectSlope q)
  TimeM.tick 1
  return (a.map (fun p => edgeSlope p q)).toList ++
    (b.map (fun p => -edgeSlope p (reflectSlope q))).toList

theorem Oracles.slopes_length (o : Oracles) (k : Frame) (q : Point) :
    (o.slopes k q).ret.length ≤ 2 := by
  cases a : (o.contact k false q).ret <;> cases b : (o.contact k true (reflectSlope q)).ret <;>
    simp [slopes,a,b]

private theorem finite_right {S : Finset Point} {q : Point} {t : ℝ}
    {a : Option Point} (bound : BoundAnswer S q a) (g : IsGreatest (activity S q) t) :
    t ∈ (a.map (fun p => edgeSlope p q)).toList := by
  have eq := bound.1.trans ((rightBound_eq_iff ⟨_,g.1⟩).mpr g)
  cases a with
  | none => exact (WithTop.coe_ne_top eq.symm).elim
  | some p =>
    have hx := (bound.2 p rfl).2
    simp [value,lineBound,hx] at eq
    simp [eq]

theorem Oracles.slopes_complete {o S} (h : Oracles.Valid o S) (k : Frame) {q : Point} {t : ℝ}
    (endpt : IsGreatest (activity (S.image k.apply) q) t ∨ IsLeast (activity (S.image k.apply) q) t) :
    t ∈ (o.slopes k q).ret := by
  simp only [slopes,TimeM.ret_bind,TimeM.ret_pure,List.mem_append]
  rcases endpt with g | l
  · exact Or.inl (finite_right (h.contact k false q ⟨_,g.1⟩) g)
  · have g : IsGreatest (activity ((S.image k.apply).image reflectSlope) (reflectSlope q)) (-t) := by
      refine ⟨(reflected_active ..).mpr l.1,fun u hu => ?_⟩
      have hu' := (reflected_active (S.image k.apply) q (-u)).mp (by simpa using hu)
      linarith [l.2 hu']
    have mem := finite_right (h.contact k true (reflectSlope q) ⟨_,g.1⟩) g
    right
    cases eq : (o.contact k true (reflectSlope q)).ret with
    | none => simp [eq] at mem
    | some p =>
      simp [eq] at mem ⊢
      linarith

structure Candidate where
  frame : Frame
  slope : ℝ
  upper : Face

def Candidate.face (c : Candidate) : Face := c.frame.inverse.face c.upper

def Candidate.Valid (c : Candidate) (S : Finset Point) (q : Point) : Prop :=
  UpperFace (S.image c.frame.apply) c.slope c.upper ∧
    dual (c.frame.apply q) c.slope = dual c.upper.a c.slope

def Oracles.test (o : Oracles) (k : Frame) (q : Point) (t : ℝ) : TimeM ℕ (Option Candidate) := do
  let f ← o.face k t
  TimeM.tick 1
  return f.bind fun z => if dual q t = dual z.a t then some ⟨k,t,z⟩ else none

def Oracles.collect (o : Oracles) (k : Frame) (q : Point) : List ℝ → TimeM ℕ (List Candidate)
  | [] => pure []
  | t :: ts => do
    let c ← o.test k q t
    let cs ← o.collect k q ts
    TimeM.tick 1
    return c.toList ++ cs

def Oracles.enumerate (o : Oracles) (q : Point) : List Frame → TimeM ℕ (List Candidate)
  | [] => pure []
  | k :: ks => do
    let ts ← o.slopes k (k.apply q)
    let z ← o.collect k (k.apply q) ts
    let tail ← o.enumerate q ks
    TimeM.tick 1
    return z ++ tail

private theorem collect_mem {o : Oracles} {k : Frame} {q : Point} (ts : List ℝ) (c : Candidate) :
    c ∈ (o.collect k q ts).ret ↔ ∃ t ∈ ts, (o.test k q t).ret = some c := by
  induction ts with
  | nil => simp [Oracles.collect]
  | cons t ts ih =>
    simp only [Oracles.collect,TimeM.ret_bind,TimeM.ret_pure,List.mem_append,Option.mem_toList,
      ih,List.mem_cons]
    grind

theorem Oracles.enumerate_spec (o : Oracles) (q : Point) (ks : List Frame) (c : Candidate) :
    c ∈ (o.enumerate q ks).ret ↔ ∃ k ∈ ks, ∃ t ∈ (o.slopes k (k.apply q)).ret,
      (o.test k (k.apply q) t).ret = some c := by
  induction ks with
  | nil => simp [Oracles.enumerate]
  | cons k ks ih =>
    simp only [Oracles.enumerate,TimeM.ret_bind,TimeM.ret_pure,List.mem_append,collect_mem,ih,List.mem_cons]
    grind

theorem Oracles.enumerate_sound {o S} (h : Oracles.Valid o S) (q : Point) {c : Candidate}
    (mem : c ∈ (o.enumerate q Frame.all).ret) : c.Valid S q := by
  obtain ⟨k,_,t,_,hit⟩ := (Oracles.enumerate_spec ..).mp mem
  have f := Oracles.face_correct h k t
  cases e : (o.face k t).ret with
  | none => simp [test,e] at hit
  | some z =>
    by_cases eq : dual (k.apply q) t = dual z.a t
    · simp [test,e,eq] at hit
      subst c
      exact ⟨by simpa [e] using f,eq⟩
    · simp [test,e,eq] at hit

theorem Oracles.enumerate_complete {o S} (h : Oracles.Valid o S) {q a : Point} {side : Bool}
    (mem : a ∈ S) (ne : q ≠ a) (ray : OnSide S q a side) :
    ∃ c ∈ (o.enumerate q Frame.all).ret, a ∈ segment ℝ c.face.a c.face.b ∧
      decide ((c.frame.apply a).1 < (c.frame.apply q).1) = side := by
  obtain ⟨k,nx,orient⟩ := Frame.choose ne side
  obtain ⟨eq,edge⟩ := OnSide.endpoint (Finset.mem_image_of_mem k.apply mem) nx
    (orient ▸ ray.frame k)
  let t := edgeSlope (k.apply q) (k.apply a)
  have hm := Oracles.slopes_complete h k edge
  have f := Oracles.face_correct h k t
  cases e : (o.face k t).ret with
  | none =>
    rw [e] at f
    exact ((Finset.nonempty_iff_ne_empty.mp (Finset.Nonempty.image ⟨a,mem⟩ k.apply)) f).elim
  | some z =>
    rw [e] at f
    have act : t ∈ activity (S.image k.apply) (k.apply q) := edge.elim And.left And.left
    have tie := (act z.a f.first).antisymm (eq ▸ f.active _ (Finset.mem_image_of_mem k.apply mem))
    have inSeg : k.apply a ∈ segment ℝ z.a z.b := f.slice ▸
      ⟨subset_convexHull ℝ _ (Finset.mem_image_of_mem k.apply mem),eq.trans tie⟩
    refine ⟨⟨k,t,z⟩,(Oracles.enumerate_spec ..).mpr ⟨k,k.mem_all,t,hm,?_⟩,?_,orient⟩
    · simp [test,e,tie]
    · change a ∈ segment ℝ (k.inverse.apply z.a) (k.inverse.apply z.b)
      rw [k.inverse.segment_image]
      exact ⟨k.apply a,inSeg,k.cancel a⟩

theorem Oracles.enumerate_bound {o K} (rate : Oracles.Budget o K) (q : Point) :
    (o.enumerate q Frame.all).time ≤ 24*K+32 ∧ (o.enumerate q Frame.all).ret.length ≤ 8 := by
  have localBound (k : Frame) (u : Point) (ts : List ℝ) :
      (o.collect k u ts).time ≤ ts.length*(2*K+3) ∧ (o.collect k u ts).ret.length ≤ ts.length := by
    induction ts with
    | nil => simp [collect]
    | cons t ts ih =>
      have v := upperFaceQuery_cost (o.vertical k false) (o.vertical k true) t
      have cf : (o.test k u t).time ≤ 2*K+2 := by
        simp only [test,face,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure,Nat.add_zero,v]
        have := rate.1 k false t
        have := rate.1 k true (-t)
        omega
      simp only [collect,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure,Nat.add_zero,
        TimeM.ret_bind,TimeM.ret_pure,List.length_cons,List.length_append,Nat.add_mul,one_mul]
      cases e : (o.test k u t).ret <;> simp <;> omega
  have allBound (ks : List Frame) :
      (o.enumerate q ks).time ≤ ks.length*(6*K+8) ∧ (o.enumerate q ks).ret.length ≤ ks.length*2 := by
    induction ks with
    | nil => simp [enumerate]
    | cons k ks ih =>
      have lc := localBound k (k.apply q) (o.slopes k (k.apply q)).ret
      have len := o.slopes_length k (k.apply q)
      have times := Nat.mul_le_mul_right (2*K+3) len
      have sc : (o.slopes k (k.apply q)).time ≤ 2*K+1 := by
        simp [slopes]; have := rate.2 k false (k.apply q); have := rate.2 k true (reflectSlope (k.apply q)); omega
      simp only [enumerate,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure,Nat.add_zero,TimeM.ret_bind,
        TimeM.ret_pure,List.length_append,List.length_cons,Nat.add_mul,one_mul]
      omega
  have := allBound Frame.all
  change _ ≤ 4*(6*K+8) ∧ _ ≤ 4*2 at this
  exact ⟨by omega,this.2⟩

end DCH.Primal
