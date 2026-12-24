module

public import DCH.Unified.Merger.MergerInit.Shoot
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

def advance (p : TaggedPoint) (c : Slider) := seek (fun q => cmp q p == .lt) c

def below (p : TaggedPoint) (c : Slider) : Bool :=
  match c.back,c.front with
  | a::_,b::_ => turn a b p == .lt
  | _,_ => false

def origins (prev : Option TaggedPoint) (c : Slider) : List TaggedPoint → List Node
  | [] => []
  | p::xs =>
    let r := advance p c
    let tail := origins (some p) r xs
    if below p r then ⟨prev,p,xs.head?⟩::tail else tail

variable {t : Params} {U S T : Finset Point} {c : Slider} {p : TaggedPoint}

theorem below_spec (h : Tests U t) (pool : Pool U c) (hp : p ∈ activePool U)
    (ne : ∀ q ∈ UpperChain T, (p.eval t).1 ≠ q.1)
    (loc : Located t T c false (p.eval t).1) :
    below p c = true ↔ p.eval t ∈ interior (upperClosure T) := by
  rw [interior_iff_roof]
  rcases c with ⟨_|⟨a,as⟩,_|⟨b,bs⟩⟩
  · refine iff_of_false (by simp [below]) ?_
    rintro ⟨⟨⟨q,m,_⟩,_⟩,_⟩
    rw [← loc.chain] at m;contradiction
  · refine iff_of_false (by simp [below]) ?_
    rintro ⟨⟨⟨q,m,lt⟩,_⟩,_⟩
    rw [← loc.chain] at m
    obtain ⟨v,mem,rfl⟩ := List.mem_map.mp m
    exact loc.future v mem lt
  · refine iff_of_false (by simp [below]) ?_
    rintro ⟨⟨_,q,m,lt⟩,_⟩
    rw [← loc.chain] at m
    obtain ⟨v,mem,rfl⟩ := List.mem_map.mp m
    simp [Slider.all] at mem
    exact lt.asymm (loc.past v (by simpa [or_comm] using mem))
  have ma := loc.vertex (q:=a) (by simp [Slider.all])
  have mb := loc.vertex (q:=b) (by simp [Slider.all])
  have lo : (a.eval t).1 < (p.eval t).1 := loc.past _ List.mem_cons_self
  have hi : (p.eval t).1 < (b.eval t).1 :=
    lt_of_le_of_ne (le_of_not_gt (loc.future _ List.mem_cons_self)) (ne _ mb)
  have span : InnerSpan (UpperChain T) (p.eval t).1 := ⟨⟨_,ma,lo⟩,_,mb,hi⟩
  obtain ⟨edge,lt⟩ := loc.edge
  have top := (graph_roof (upperChain_increasing T)
    ((p.eval t).1,edgeHeight (a.eval t) (b.eval t) (p.eval t).1)).mp
      ⟨_,edge,⟨lo.le,hi.le⟩,rfl⟩
  have neg (u : ℝ) : u*((b.eval t).1-(a.eval t).1) < 0 ↔ u < 0 := by
    simpa using (show u*((b.eval t).1-(a.eval t).1) < 0*((b.eval t).1-(a.eval t).1) ↔ u < 0
      from mul_lt_mul_iff_left₀ (sub_pos.mpr lt))
  simp only [below,beq_iff_eq,turn,
    (signs (h.turn _ (pool a (by simp [Slider.all])) _ (pool b (by simp [Slider.all])) _ hp)).1,
    oriented _ _ _ lt,neg,sub_neg,span,true_and]
  rw [← top.2]

def Node.clean (U : Finset Point) (n : Node) :=
  (∀ x ∈ n.prev, x ∈ activePool U) ∧ n.pt ∈ activePool U ∧ (∀ x ∈ n.next, x ∈ activePool U)

theorem origins_spec (h : Tests U t) (xs : List TaggedPoint) (prev : Option TaggedPoint)
    (pool : Pool U c) (pts : ∀ p ∈ xs, p ∈ activePool U) (old : ∀ p ∈ prev, p ∈ activePool U)
    (ord : (xs.map (TaggedPoint.eval t)).Pairwise (fun p q => p.1 < q.1))
    (ready : ∀ p ∈ xs, Ready t T c false (p.eval t).1)
    (ne : ∀ p ∈ xs, ∀ q ∈ UpperChain T, (p.eval t).1 ≠ q.1) :
    let ns := origins prev c xs
    let vs := xs.map (TaggedPoint.eval t)
    (∀ n ∈ ns, n.clean U) ∧
    (ns.map (Node.eval t)).Sublist (Overlay.records (prev.map (TaggedPoint.eval t)) vs) ∧
    ns.map (fun n => n.pt.eval t) = vs.filter (fun v => decide (v ∈ interior (upperClosure T))) := by
  induction xs generalizing c prev with
  | nil => exact ⟨by simp [origins],.slnil,rfl⟩
  | cons p xs ih =>
    have hp := pts p List.mem_cons_self
    have loc : Located t T (advance p c) false (p.eval t).1 :=
      seek_located (ready p List.mem_cons_self) _ (by
        intro q m
        simp [cmp_lt h (pool _ (List.mem_append_right _ m)) hp,earlier])
    have pl : Pool U (advance p c) := by unfold Pool advance;rw [seek_all];exact pool
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp ord
    have keep : ∀ q ∈ xs, Ready t T (advance p c) false (q.eval t).1 :=
      fun q m => loc.toReady.mono (first _ (List.mem_map_of_mem m)).le
    obtain ⟨cl,sub,eq⟩ := ih (some p) pl (fun _ m => pts _ (.tail _ m))
      (by simpa using hp) rest keep (fun _ m => ne _ (.tail _ m))
    have clean : Node.clean U ⟨prev,p,xs.head?⟩ :=
      ⟨old,hp,fun x m => pts _ (.tail _ (List.mem_of_mem_head? m))⟩
    have decide' := below_spec h pl hp (ne _ List.mem_cons_self) loc
    simp only [origins,Overlay.records,List.map_cons,List.filter_cons,decide_eq_true_eq,← decide']
    split
    · refine ⟨List.forall_mem_cons.mpr ⟨clean,cl⟩,?_,by simp [eq]⟩
      rw [List.map_cons,List.head?_map]
      exact .cons_cons _ sub
    exact ⟨cl,.cons _ sub,eq⟩

end Ray
end DCH.Unified.Merger.MergerInit
