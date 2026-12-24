module

public import DCH.Merger.Multiplicity
import Mathlib.Tactic

/-! # Directional bridge search on two fixed separated chains

The coordinate window records the remaining admissible identities. Index bounds
describe that window mathematically. Each accepted bypass and each ordinary
step discards the tested endpoint and the side ruled out by the local test.
-/

@[expose] public section

namespace DCH.Merger

structure Window where
  lo : ℕ
  atIndex : ℕ
  hi : ℕ

def Window.Inside (w : Window) (goal : ℕ) : Prop :=
  w.lo ≤ goal ∧ goal < w.hi

def Window.size (w : Window) : ℕ := w.hi - w.lo

/-- One neighbor step unless an admissible directed bypass is present. -/
def Window.move (w : Window) (forward : Bool) (jump : Option ℕ) : Window :=
  if forward then
    let idx := match jump with
      | some j => if w.atIndex < j ∧ j < w.hi then j else w.atIndex+1
      | none => w.atIndex+1
    ⟨w.atIndex+1,idx,w.hi⟩
  else
    let idx := match jump with
      | some j => if w.lo ≤ j ∧ j < w.atIndex then j else w.atIndex-1
      | none => w.atIndex-1
    ⟨w.lo,idx,w.atIndex⟩

theorem Window.move_spec {w : Window} (hw : w.Inside w.atIndex) {goal : ℕ}
    (hg : w.Inside goal) {forward : Bool} (hdir : if forward then w.atIndex < goal else goal < w.atIndex)
    (jump : Option ℕ) : let v := w.move forward jump
      v.Inside v.atIndex ∧ v.Inside goal ∧ v.size < w.size ∧
      (∀ j, v.Inside j → w.Inside j ∧ j ≠ w.atIndex) := by
  rcases w with ⟨l,i,r⟩
  cases forward <;> cases jump <;> simp_all [Window.Inside,Window.move,Window.size]
  all_goals (try split_ifs) <;> grind

/-- The immutable fixed chain stores the adjacent links of each input
position. Order and completeness are representation invariants. -/
structure SearchChain (S : Finset Point) where
  length : ℕ
  node : ℕ → Neighbors
  valid : ∀ i < length, (node i).Valid S
  ordered : ∀ i < length, ∀ j < length, i < j ↔ (node i).point.1 < (node j).point.1
  all : ∀ p ∈ upperVertices S, ∃ i < length, (node i).point = p

structure SearchPosition where
  left : Window
  right : Window

/-- A request for the directed bypass at a source endpoint. The two Boolean
keys distinguish the chain and the requested direction. -/
abbrev Bypasses := Bool → ℕ → Bool → Option ℕ

def SearchPosition.move (st : SearchPosition) (side forward : Bool) (jump : Bypasses) :
    SearchPosition :=
  if side then {st with right := st.right.move forward (jump true st.right.atIndex forward)}
  else {st with left := st.left.move forward (jump false st.left.atIndex forward)}

def SearchPosition.Inside (st : SearchPosition) (key : Bool × ℕ) : Prop :=
  if key.1 then st.right.Inside key.2 else st.left.Inside key.2

abbrev SearchPosition.source (st : SearchPosition) (side : Bool) : Bool × ℕ :=
  (side, if side then st.right.atIndex else st.left.atIndex)

def SearchPosition.size (st : SearchPosition) : ℕ := st.left.size + st.right.size

def SearchPosition.Valid (st : SearchPosition) (m n gi gj : ℕ) : Prop :=
  st.left.Inside st.left.atIndex ∧ st.left.Inside gi ∧ st.left.hi ≤ m ∧
    st.right.Inside st.right.atIndex ∧ st.right.Inside gj ∧ st.right.hi ≤ n

theorem SearchPosition.move_spec {st : SearchPosition} {m n gi gj : ℕ} (h : st.Valid m n gi gj)
    (side forward : Bool) (jump : Bypasses)
    (hdir : if side then (if forward then st.right.atIndex < gj else gj < st.right.atIndex)
        else (if forward then st.left.atIndex < gi else gi < st.left.atIndex)) :
    let v := st.move side forward jump
    v.Valid m n gi gj ∧ v.size < st.size ∧
    (∀ k, v.Inside k → st.Inside k ∧ k ≠ st.source side) ∧ st.Inside (st.source side) := by
  obtain ⟨hli,hlg,hlm,hri,hrg,hrn⟩ := h
  cases side with
  | false =>
    have ⟨hi,hg,hsize,hcut⟩ := Window.move_spec hli hlg hdir (jump false st.left.atIndex forward)
    have hhi : (st.left.move forward (jump false st.left.atIndex forward)).hi ≤ m := by
      cases forward <;> simp_all [Window.move,Window.Inside]; omega
    refine ⟨⟨hi,hg,hhi,hri,hrg,hrn⟩,Nat.add_lt_add_right hsize _,?_,hli⟩
    rintro ⟨s,j⟩ hk
    cases s
    · exact ⟨(hcut j hk).1,fun he => (hcut j hk).2 (congrArg Prod.snd he)⟩
    · exact ⟨hk,by intro he; cases he⟩
  | true =>
    have ⟨hi,hg,hsize,hcut⟩ := Window.move_spec hri hrg hdir (jump true st.right.atIndex forward)
    have hhi : (st.right.move forward (jump true st.right.atIndex forward)).hi ≤ n := by
      cases forward <;> simp_all [Window.move,Window.Inside]; omega
    refine ⟨⟨hli,hlg,hlm,hi,hg,hhi⟩,Nat.add_lt_add_left hsize _,?_,hri⟩
    rintro ⟨s,j⟩ hk
    cases s
    · exact ⟨hk,by intro he; cases he⟩
    · exact ⟨(hcut j hk).1,fun he => (hcut j hk).2 (congrArg Prod.snd he)⟩

structure SearchResult where
  final : SearchPosition
  departures : List (Bool × ℕ)
  tests : ℕ

def BridgeMove.step : BridgeMove → Option (Bool × Bool)
  | .found => none
  | .leftPrev => some (false,false)
  | .leftNext => some (false,true)
  | .rightPrev => some (true,false)
  | .rightNext => some (true,true)

/-- Fuel is an upper bound on remaining candidates, enforced by the decreasing
window theorem. The zero-fuel case is unreachable on a represented search. -/
noncomputable def bridgeLoop {U V : Finset Point} (A : SearchChain U) (B : SearchChain V)
    (z : ℝ) (jump : Bypasses) : ℕ → SearchPosition → Option SearchResult
  | 0, _ => none
  | fuel+1, st =>
    match (direction (A.node st.left.atIndex) (B.node st.right.atIndex) z).step with
    | none => some ⟨st,[],1⟩
    | some (side,forward) => do
      let r ← bridgeLoop A B z jump fuel (st.move side forward jump)
      return ⟨r.final,st.source side :: r.departures,r.tests+1⟩

/-- Every nonterminal test directs the chosen endpoint toward an actual
contact index on the represented separated chains. -/
theorem search_step_towards {U V : Finset Point} (A : SearchChain U) (B : SearchChain V)
    {z : ℝ} (left : ∀ x ∈ U, x.1 < z) (right : ∀ x ∈ V, z < x.1)
    {gi gj : ℕ} {t : ℝ} (goal : BridgeContacts U V (A.node gi).point (B.node gj).point t)
    {st : SearchPosition} (valid : st.Valid A.length B.length gi gj) {side forward : Bool}
    (step : (direction (A.node st.left.atIndex) (B.node st.right.atIndex) z).step = some (side,forward)) :
    if side then (if forward then st.right.atIndex < gj else gj < st.right.atIndex)
      else (if forward then st.left.atIndex < gi else gi < st.left.atIndex) := by
  have ha := valid.1.2.trans_le valid.2.2.1
  have hb := valid.2.2.2.1.2.trans_le valid.2.2.2.2.2
  have hgi := valid.2.1.2.trans_le valid.2.2.1
  have hgj := valid.2.2.2.2.1.2.trans_le valid.2.2.2.2.2
  let m := direction (A.node st.left.atIndex) (B.node st.right.atIndex) z
  have hcorr := separatedBridgeDirection (A.valid _ ha) (B.valid _ hb) left right goal
  change m.Correct _ _ _ _ _ _ at hcorr
  change m.step = _ at step
  cases he : m <;> simp_all only [BridgeMove.step,Option.some.injEq,Prod.mk.injEq,BridgeMove.Correct,reduceCtorEq] <;>
    obtain ⟨rfl,rfl⟩ := step
  · exact (A.ordered gi hgi _ ha).mpr hcorr
  · exact (A.ordered _ ha gi hgi).mpr hcorr
  · exact (B.ordered gj hgj _ hb).mpr hcorr
  · exact (B.ordered _ hb gj hgj).mpr hcorr

/-- Correctness of a run includes the returned bridge, one terminal test, and
the history of discarded positions within the original admissible window. -/
structure SearchResult.Valid {U V : Finset Point} (A : SearchChain U) (B : SearchChain V)
    (initial : SearchPosition) (r : SearchResult) : Prop where
  contact : let a := (A.node r.final.left.atIndex).point
            let b := (B.node r.final.right.atIndex).point
            BridgeContacts U V a b (edgeSlope a b)
  once : r.departures.Nodup
  tests : r.tests = r.departures.length+1
  initial : ∀ k ∈ r.departures, initial.Inside k

theorem bridgeLoop_correct {U V : Finset Point} (A : SearchChain U) (B : SearchChain V)
    {z : ℝ} (left : ∀ x ∈ U, x.1 < z) (right : ∀ x ∈ V, z < x.1)
    (jump : Bypasses) {gi gj : ℕ} {t : ℝ}
    (hgoal : BridgeContacts U V (A.node gi).point (B.node gj).point t)
    (fuel : ℕ) (st : SearchPosition) (h : st.Valid A.length B.length gi gj)
    (hbudget : st.size < fuel) :
    ∃ r, bridgeLoop A B z jump fuel st = some r ∧ r.Valid A B st := by
  induction fuel generalizing st with
  | zero => omega
  | succ fuel ih =>
    have hi := h.1.2.trans_le h.2.2.1
    have hj := h.2.2.2.1.2.trans_le h.2.2.2.2.2
    let m := direction (A.node st.left.atIndex) (B.node st.right.atIndex) z
    have hcorr := separatedBridgeDirection (A.valid _ hi) (B.valid _ hj) left right hgoal
    change m.Correct _ _ _ _ _ _ at hcorr
    rw [bridgeLoop]
    rw [show direction (A.node st.left.atIndex) (B.node st.right.atIndex) z = m from rfl]
    cases hm : m.step with
    | none =>
      have found : m = .found := by cases he : m <;> simp_all [BridgeMove.step]
      rw [found] at hcorr
      exact ⟨_,rfl,⟨hcorr,.nil,rfl,by simp⟩⟩
    | some pair =>
      obtain ⟨side,forward⟩ := pair
      have hdir : if side then (if forward then st.right.atIndex < gj else gj < st.right.atIndex)
          else (if forward then st.left.atIndex < gi else gi < st.left.atIndex) :=
        search_step_towards A B left right hgoal h hm
      obtain ⟨hn,hsize,hcut,hsrc⟩ := st.move_spec h side forward jump hdir
      obtain ⟨r,hr,hrv⟩ := ih _ hn (by omega)
      simp only [hr]
      refine ⟨_,rfl,⟨hrv.contact, List.nodup_cons.mpr ⟨?_,hrv.once⟩, ?_, ?_⟩⟩
      · intro hm'
        exact (hcut _ (hrv.initial _ hm')).2 rfl
      · simp [hrv.tests]
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact hsrc
        · exact (hcut _ (hrv.initial _ hk)).1

private theorem bridge_on_vertices {U V : Finset Point} (hU : U.Nonempty) (hV : V.Nonempty)
    (sep : Separated U V) : ∃ a ∈ upperVertices U, ∃ b ∈ upperVertices V,
      ∃ t, BridgeContacts U V a b t := by
  have hne (S : Finset Point) (hs : S.Nonempty) : (vertexFinset S).Nonempty := by
    by_contra! hn
    have he : upperVertices S = ∅ := by
      ext p
      simp only [← mem_vertexFinset,hn,Finset.notMem_empty,Set.mem_empty_iff_false]
    obtain ⟨p,hp⟩ := hs
    have hcl := subset_upperClosure (↑S : Set Point) hp
    rw [← upperClosure_upperVertices,he,upperClosure_empty] at hcl
    exact hcl
  obtain ⟨a,b,t,H⟩ := exists_separated_bridge (hne U hU) (hne V hV)
    (fun a ha b hb => sep _ (upperVertices_subset _ (mem_vertexFinset.mp ha))
      _ (upperVertices_subset _ (mem_vertexFinset.mp hb)))
  have hg {S : Finset Point} {p : Point} (hmin : ∀ x ∈ vertexFinset S, dual p t ≤ dual x t) :
      ∀ x ∈ S, dual p t ≤ dual x t := by
    intro x hx
    have hxc := subset_upperClosure (↑S : Set Point) hx
    rw [← upperClosure_upperVertices] at hxc
    exact dual_le_on_upperClosure (fun x hv => hmin x (mem_vertexFinset.mpr hv)) x hxc
  exact ⟨a,mem_vertexFinset.mp H.mem_left,b,mem_vertexFinset.mp H.mem_right,t,
    upperVertices_subset _ (mem_vertexFinset.mp H.mem_left),
    upperVertices_subset _ (mem_vertexFinset.mp H.mem_right),H.meet,hg H.left,hg H.right⟩

/-- Beginning at the facing ends, a search on represented separated chains
finds the full common bridge for *any* supplied directed bypass map. Its
visited source identities are distinct and the number of local tests is one
plus the number of departures. -/
theorem separated_bridge_search {U V : Finset Point} (A : SearchChain U) (B : SearchChain V)
    (hU : U.Nonempty) (hV : V.Nonempty) {z : ℝ} (left : ∀ x ∈ U, x.1 < z)
    (right : ∀ x ∈ V, z < x.1) (jump : Bypasses) :
    let st : SearchPosition := ⟨⟨0,A.length-1,A.length⟩,⟨0,0,B.length⟩⟩
    ∃ r, bridgeLoop A B z jump (A.length+B.length+1) st = some r ∧ r.Valid A B st := by
  obtain ⟨a,ha,b,hb,t,ht⟩ := bridge_on_vertices hU hV (fun x hx y hy => (left _ hx).trans (right _ hy))
  obtain ⟨i,hi,hei⟩ := A.all a ha
  obtain ⟨j,hj,hej⟩ := B.all b hb
  apply bridgeLoop_correct A B left right jump (gi := i) (gj := j) (t := t) (by simpa only [hei,hej] using ht)
  · simp [SearchPosition.Valid,Window.Inside]
    omega
  · simp [SearchPosition.size, Window.size]

end DCH.Merger
