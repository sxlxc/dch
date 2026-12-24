module

public import DCH.Kinetic.Primary

/-! A cursor scan reads two forward links at most per crossed edge. Its
result erases to the geometric walk, with exactly the same hop count.
The executable path carries its private address from one hop to the next. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic

open Envelope Tournament Cslib.Algorithms.Lean

def near {K} (P : Primary K) (k : K) (a : P.Location) (r : P.resident k a)
    (v : P.point a ∈ upperVertices (P.lines k)) : Previous (P.lines k) (P.point a) :=
  match h : (P.follow k a).ret with
  | none => .first (by simpa [←P.follow_value k a r,h] using P.previous_ok k (P.point a) v)
  | some b => .edge (P.point b) (by simpa [←P.follow_value k a r,h] using P.previous_ok k (P.point a) v)

def Previous.value {B p} : Previous B p → Option Point
  | .first _ => none
  | .edge q _ => some q

theorem Previous.value_injective {B p} : Function.Injective (@Previous.value B p) := by
  rintro a b h
  cases a <;> cases b <;> simp_all [Previous.value]

theorem prev_value {K} (P : Primary K) (k : K) (a : Point) (v : a ∈ upperVertices (P.lines k)) :
    (P.prev k a v).value = P.previous k a := by
  unfold Primary.prev
  split <;> rename_i h <;> simp [Previous.value,h]

theorem near_eq {K} (P : Primary K) (k : K) (a : P.Location) (r : P.resident k a)
    (v : P.point a ∈ upperVertices (P.lines k)) : near P k a r v = P.prev k (P.point a) v := by
  apply Previous.value_injective
  rw [prev_value,←P.follow_value k a r]
  unfold near
  split <;> rename_i h <;> simp [Previous.value,h]

structure CursorScan (L : Type) where
  loc : L
  expires : WithTop ℝ
  hops : ℕ
  time : ℕ

def exitTime {K} (P : Primary K) (b : P.Location) (next : Option P.Location) : WithTop ℝ :=
  next.elim ⊤ (fun q => ↑(edgeSlope (P.point q) (P.point b)))

/-- The integer guard is the block's stored size bound. It also makes the
operation total on ill-formed input addresses. -/
def scan {K} (P : Primary K) (k : K) (u : ℝ) : ℕ → P.Location → WithTop ℝ → CursorScan P.Location
  | 0, cursor, e => ⟨cursor,e,0,1⟩
  | n+1, cursor, e =>
    if (u:WithTop ℝ) < e then ⟨cursor,e,0,1⟩ else
    let step := P.follow k cursor
    match step.ret with
    | none => ⟨cursor,e,0,step.time+1⟩
    | some b =>
      let next := P.follow k b
      let tail := scan P k u n b (exitTime P b next.ret)
      ⟨tail.loc,tail.expires,tail.hops+1,tail.time+step.time+next.time+2⟩

theorem exit_eq {K} (P : Primary K) (k : K) (a : P.Location) (r : P.resident k a) {z}
    (hp : P.point a ∈ P.lines k) (act : RightActive (P.lines k) (P.point a) z) :
    exitTime P a (P.follow k a).ret = (fromNeighbor _ hp act (P.prev k _ (act.vertex hp))).expires := by
  rw [←near_eq P k a r]
  unfold near
  split <;> rename_i eq <;> simp [eq,exitTime,fromNeighbor]

theorem scan_correct {K} (P : Primary K) (k : K) (u : ℝ) (n : ℕ) :
    ∀ {t : ℝ} (a : RightAnswer (P.lines k) t) (b : P.Location), P.resident k b →
    a.line = P.point b → ∀ (fwd : t ≤ u), leftCount (P.lines k) a.line < n →
    let z := scan P k u n b a.expires
    let w := walk (P.prev k) a u fwd
    P.resident k z.loc ∧ (P.point z.loc,z.expires) = record w.answer ∧
      z.hops = w.arrivals.length ∧ z.time ≤ 4*z.hops+1 := by
  induction n with
  | zero => intro _ _ _ _ _ _ cap; omega
  | succ n ih =>
    intro t a source res same fwd cap
    have current := a.rightActive.vertex a.stored
    by_cases early : (u:WithTop ℝ) < a.expires
    · rw [walk,dite_eq_left early]
      simp only [scan,early,ite_true]
      exact ⟨res,Prod.ext same.symm rfl,rfl,le_rfl⟩
    · cases h : (P.follow k source).ret with
      | none =>
        have rule := P.previous_ok k a.line current
        rw [same,←P.follow_value k source res,h] at rule
        exact (early (by simp [forever_of_first a (same ▸ rule)])).elim
      | some b =>
        have edge := P.previous_ok k a.line current
        rw [same,←P.follow_value k source res,h] at edge
        change Adjacent _ (P.point b) (P.point source) at edge
        have adj : Adjacent (upperVertices (P.lines k)) (P.point b) a.line := same ▸ edge
        have resident := P.follow_resident k source res b h
        let next := fromNeighbor (P.point b) (upperVertices_subset _ adj.1) (rightActive_edge adj) (P.prev k _ adj.1)
        have e : exitTime P b (P.follow k b).ret = next.expires := exit_eq P k b resident _ _
        have later : edgeSlope (P.point b) a.line ≤ u :=
          WithTop.coe_le_coe.mp (show (edgeSlope (P.point b) a.line : WithTop ℝ) ≤ ↑u by
            rw [←expires_edge adj a rfl]; exact le_of_not_gt early)
        have first : P.prev k a.line current = .edge (P.point b) adj := by
          apply Previous.value_injective
          rw [prev_value]
          change P.previous k a.line = some (P.point b)
          rw [same,←P.follow_value k source res,h]; rfl
        have count : leftCount (P.lines k) next.line < n := by
          change leftCount (P.lines k) (P.point b) < _
          have := leftCount_lt adj
          omega
        obtain ⟨rr,geom,hops,ticks⟩ := ih next b resident rfl later count
        rw [walk,dite_eq_right early,first]
        simp only [scan,early,ite_false,h,e]
        refine ⟨rr,geom,congrArg (·+1) hops,?_⟩
        have c₁ := P.follow_ticks k source res
        have c₂ := P.follow_ticks k b resident
        omega

def walkLocated {K} (P : Primary K) (k : K) (u : ℝ) (cursor : P.Location) (expires : WithTop ℝ) :=
  scan P k u (P.weight k+1) cursor expires

theorem walkLocated_correct {K} (P : Primary K) (k : K) {t u} (a : RightAnswer (P.lines k) t)
    (b : P.Location) (res : P.resident k b) (same : a.line = P.point b) (fwd : t ≤ u) :
    let z := walkLocated P k u b a.expires
    let w := walk (P.prev k) a u fwd
    P.resident k z.loc ∧ (P.point z.loc,z.expires) = record w.answer ∧
      z.hops = w.arrivals.length ∧ z.time ≤ 4*z.hops+1 := by
  have cap := P.fit k
  have size := Finset.card_filter_le (vertexFinset (P.lines k)) (fun q : Point => q.1 < a.line.1)
  have sub := Finset.card_le_card (show vertexFinset (P.lines k) ⊆ P.lines k from fun q h =>
    upperVertices_subset _ (mem_vertexFinset.mp h))
  apply scan_correct P k u _ a b res same fwd
  unfold leftCount
  omega

end DCH.Kinetic
