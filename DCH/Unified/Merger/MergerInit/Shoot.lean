module

public import DCH.Unified.Merger.MergerInit.Bracket
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

namespace Ray

def test (d : Bool) (a b q : TaggedPoint) : Bool :=
  if d then before q b || turn a b q != .lt else cmp q a == .lt && turn a b q == .lt

def shoot (d : Bool) (p : TaggedPoint) (other : Option TaggedPoint) (c : Slider) : SymX × Slider :=
  match other with
  | none => (.point p,c)
  | some q =>
    let a := if d then q else p
    let b := if d then p else q
    let r := seek (test d a b) c
    (answer a b r,r)

def Pool (U : Finset Point) (c : Slider) := ∀ q ∈ c.all, q ∈ activePool U

variable {t : Params} {U S T : Finset Point} {c : Slider} {d : Bool}
    {a b q p : TaggedPoint} {z : Point}

theorem cmp_lt (h : Tests U t) (x : a ∈ activePool U) (y : b ∈ activePool U) :
    cmp a b = .lt ↔ (a.eval t).1 < (b.eval t).1 := by
  rw [(signs (h.x _ x _ y)).1,sub_neg]

theorem cmp_le (h : Tests U t) (x : a ∈ activePool U) (y : b ∈ activePool U) :
    before a b = true ↔ (a.eval t).1 ≤ (b.eval t).1 := by
  simp [before,(signs (h.x _ x _ y)).2,sub_pos]

theorem answer_pool (pa : a ∈ activePool U) (pb : b ∈ activePool U) (pool : Pool U c) :
    ∀ v ∈ (answer a b c).points, v ∈ activePool U := by
  rcases c with ⟨_|⟨u,us⟩,_|⟨v,vs⟩⟩ <;>
    simp [answer,SymX.points,pa,pb] <;> first
    | exact pool _ (by simp [Slider.all])
    | exact ⟨pool _ (by simp [Slider.all]),pool _ (by simp [Slider.all])⟩

theorem line_spec (h : Tests U t) (pa : a ∈ activePool U) (pb : b ∈ activePool U)
    (pool : Pool U c) (line : Line T d (a.eval t) (b.eval t) (p.eval t) z)
    (ready : Ready t T c d z.1) :
    let r := seek (test d a b) c
    Eligible U t (answer a b r) ∧ (answer a b r).evalX t = z.1 ∧ Ready t T r d z.1 := by
  have loc := seek_located ready (test d a b) (by
    intro q m
    have mem : q ∈ c.all := List.mem_append_right _ m
    have turn' := (signs (h.turn _ pa _ pb _ (pool q mem))).1
    have eq := line.threshold (ready.vertex mem)
    have e := line.origin
    cases d
    · change a.eval t = p.eval t at e
      simpa [test,cmp_lt h (pool q mem) pa,turn,turn',e] using eq
    change b.eval t = p.eval t at e
    simpa [test,cmp_le h (pool q mem) pb,turn,turn',e] using eq)
  obtain ⟨den,val⟩ := answer_spec line loc
  have pl : Pool U (seek (test d a b) c) := by unfold Pool;rw [seek_all];exact pool
  exact ⟨⟨answer_pool pa pb pl,den⟩,val,loc.toReady⟩

theorem shoot_all (d : Bool) (p : TaggedPoint) (q : Option TaggedPoint) (c : Slider) :
    (shoot d p q c).2.all = c.all := by
  cases q
  · rfl
  exact seek_all ..

structure Node where
  prev : Option TaggedPoint
  pt : TaggedPoint
  next : Option TaggedPoint

def Node.eval (t : Params) (n : Node) : DCH.Merger.Neighbors :=
  ⟨n.prev.map (TaggedPoint.eval t),n.pt.eval t,n.next.map (TaggedPoint.eval t)⟩

def Node.valid (U : Finset Point) (t : Params) (n : Node) (v : PointCertificate S T ∅) :=
  (∀ x ∈ n.prev, x ∈ activePool U) ∧ n.pt ∈ activePool U ∧
  (∀ x ∈ n.next, x ∈ activePool U) ∧ (n.eval t).Valid S ∧ n.pt.eval t = v.origin

theorem shoot_left {n : Node} {v : PointCertificate S T ∅}
    (chain : ∀ q ∈ S, q ∈ upperVertices S) (h : Tests U t) (node : n.valid U t v) (pool : Pool U c) (ready : Ready t T c false v.left.1) :
    let r := shoot false n.pt n.next c
    Eligible U t r.1 ∧ r.1.evalX t = v.left.1 ∧ Ready t T r.2 false v.left.1 := by
  obtain ⟨_,pp,pq,hv,eq⟩ := node
  have adj := hv.next_ok
  cases e : n.next with
  | none =>
    simp only [Node.eval,e,Option.map_none] at adj
    have none : v.rays.toRight = none := by
      cases s : v.rays.toRight with
      | none => rfl
      | some k =>
        have hit := v.rays.rightEdge
        rw [s] at hit
        obtain ⟨q,m,lt,_⟩ := hit.1
        have vert : q ∈ upperVertices S := by
          exact (show ∀ q ∈ S, q ∈ upperVertices S from chain) q m
        exact (lt.not_ge (eq ▸ adj q vert)).elim
    exact ⟨⟨by simp [shoot,SymX.points,pp],trivial⟩,
      by simp [shoot,SymX.evalX,PointCertificate.left,VertexRays.leftPoint,none,eq],ready⟩
  | some q =>
    simp only [Node.eval,e,Option.map_some,eq] at adj
    have l := left_line v adj.2.2.1 (v.rays.right_of_adjacent adj)
    rw [← eq] at l
    exact line_spec h pp (pq q e) pool l ready

theorem shoot_right {n : Node} {v : PointCertificate S T ∅}
    (chain : ∀ q ∈ S, q ∈ upperVertices S) (h : Tests U t) (node : n.valid U t v) (pool : Pool U c) (ready : Ready t T c true v.right.1) :
    let r := shoot true n.pt n.prev c
    Eligible U t r.1 ∧ r.1.evalX t = v.right.1 ∧ Ready t T r.2 true v.right.1 := by
  obtain ⟨pq,pp,_,hv,eq⟩ := node
  have adj := hv.prev_ok
  cases e : n.prev with
  | none =>
    simp only [Node.eval,e,Option.map_none] at adj
    have none : v.rays.toLeft = none := by
      cases s : v.rays.toLeft with
      | none => rfl
      | some k =>
        have hit := v.rays.leftEdge
        rw [s] at hit
        obtain ⟨q,m,lt,_⟩ := hit.1
        have vert : q ∈ upperVertices S := by
          exact (show ∀ q ∈ S, q ∈ upperVertices S from chain) q m
        exact (lt.not_ge (eq ▸ adj q vert)).elim
    exact ⟨⟨by simp [shoot,SymX.points,pp],trivial⟩,
      by simp [shoot,SymX.evalX,PointCertificate.right,VertexRays.rightPoint,none,eq],ready⟩
  | some q =>
    simp only [Node.eval,e,Option.map_some,eq] at adj
    have l := right_line v adj.2.2.1 (v.rays.left_of_adjacent adj)
    rw [← eq] at l
    exact line_spec h (pq q e) pp pool l ready

end Ray
end DCH.Unified.Merger.MergerInit
