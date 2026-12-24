module

public import DCH.Unified.Merger.MergerInit.Origins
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

def trace (l r : Slider) : List Node → List Marker
  | [] => []
  | n::ns =>
    let a := shoot false n.pt n.next l
    let b := shoot true n.pt n.prev r
    ⟨.point n.pt,a.1,b.1⟩ :: trace a.2 b.2 ns

def markers (A B : List TaggedPoint) :=
  trace (start B) (start B) (origins none (start B) A)

variable {t : Params} {U S T : Finset Point} {l r : Slider}
    {ns : List Node} {cs : List (PointCertificate S T ∅)}

theorem trace_spec (h : Tests U t) (chain : ∀ q ∈ S, q ∈ upperVertices S)
    (pl : Pool U l) (pr : Pool U r) (valid : List.Forall₂ (Node.valid U t) ns cs)
    (sorted : cs.Pairwise (fun a b => a.origin.1 < b.origin.1))
    (left : ∀ v ∈ cs, Ready t T l false v.left.1) (right : ∀ v ∈ cs, Ready t T r true v.right.1) :
    List.Forall₂ (Agrees U t) (trace l r ns) (cs.map Selected.ofCertificate) := by
  induction valid generalizing l r with
  | nil => exact .nil
  | @cons n v nodes certs a _ ih =>
    obtain ⟨x,ex,ra⟩ := shoot_left chain h a pl (left _ List.mem_cons_self)
    obtain ⟨y,ey,rb⟩ := shoot_right chain h a pr (right _ List.mem_cons_self)
    obtain ⟨lt,ord⟩ := List.pairwise_cons.mp sorted
    rw [trace,List.map_cons]
    refine .cons ⟨⟨?_,trivial⟩,x,y,congrArg Prod.fst a.2.2.2.2,ex,ey,
      ⟨n.pt,rfl,a.2.2.2.2⟩⟩
      (ih ?_ ?_ ord (fun w m => ra.mono (v.left_exit_mono w (lt _ m)))
        (fun w m => rb.mono (v.right_exit_mono w (lt _ m))))
    · simpa [SymX.points] using a.2.1
    · unfold Pool;rw [shoot_all];exact pl
    unfold Pool;rw [shoot_all];exact pr

theorem relate (clean : ∀ n ∈ ns, n.clean U)
    (valid : ∀ n ∈ ns, (n.eval t).Valid S)
    (eq : ns.map (fun n => n.pt.eval t) = cs.map (fun c => c.origin)) :
    List.Forall₂ (Node.valid U t) ns cs := by
  induction ns generalizing cs with
  | nil => cases cs with
           | nil => exact .nil
           | cons => contradiction
  | cons n ns ih =>
    cases cs with
    | nil => contradiction
    | cons v vs =>
      obtain ⟨a,b⟩ := List.cons.inj eq
      obtain ⟨p,q,r⟩ := clean _ List.mem_cons_self
      exact .cons ⟨p,q,r,valid _ List.mem_cons_self,a⟩
        (ih (fun _ m => clean _ (.tail _ m)) (fun _ m => valid _ (.tail _ m)) b)

theorem markers_spec {X Y : List TaggedPoint} {A B : List Point}
    (h : Tests U t) (px : ∀ p ∈ X, p ∈ activePool U) (py : ∀ p ∈ Y, p ∈ activePool U)
    (ex : X.map (TaggedPoint.eval t) = A) (ey : Y.map (TaggedPoint.eval t) = B)
    (legal : (Inputs.mk A B).Legal)
    (gp : GeneralPosition (A.toFinset ∪ B.toFinset : Finset Point))
    (dis : Disjoint A.toFinset B.toFinset) :
    List.Forall₂ (Agrees U t) (markers X Y) (candidates A B) := by
  have ca : A = UpperChain A.toFinset := legal.1
  have cb : B = UpperChain B.toFinset := legal.2
  have ord : A.Pairwise (fun p q => p.1 < q.1) := ca ▸ upperChain_increasing A.toFinset
  have vertices (q : Point) : q ∈ A ↔ q ∈ upperVertices A.toFinset := by rw [← mem_upperChain];exact (show q ∈ A ↔ q ∈ UpperChain A.toFinset from iff_of_eq (congrArg (q ∈ ·) ca))
  have base : BaseChain A.toFinset A := ⟨ord,vertices,fun _ => List.mem_toFinset.symm⟩
  have pool : Pool U (start Y) := py
  have init (d x) : Ready t B.toFinset (start Y) d x :=
    ⟨ey.trans cb,by simp [start]⟩
  have ne (p : TaggedPoint) (m : p ∈ X) (q : Point) (n : q ∈ UpperChain B.toFinset) :
      (p.eval t).1 ≠ q.1 := by
    have ma : p.eval t ∈ A.toFinset := List.mem_toFinset.mpr (ex ▸ List.mem_map_of_mem m)
    have mb := upperVertices_subset _ (mem_upperChain.mp n)
    intro eq
    have same := gp.columns (Finset.mem_union_left _ ma) (Finset.mem_union_right _ mb) eq
    exact Finset.disjoint_left.mp dis ma (same ▸ mb)
  obtain ⟨clean,sub,eq⟩ := origins_spec h X none pool px (by simp) (by rw [ex];exact ord)
    (fun _ _ => init _ _) ne
  rw [ex] at sub eq
  apply trace_spec h (fun q m => (vertices q).mp (List.mem_toFinset.mp m)) pool pool _
    PointCertificate.candidates_sorted (fun _ _ => init _ _) (fun _ _ => init _ _)
  apply relate clean (fun _ m => records_valid base _ (sub.mem (List.mem_map_of_mem m)))
  rw [eq]
  change _ = ((UpperChain A.toFinset).filterMap _).map _
  rw [← ca]
  exact (origin_filter_aux A (fun q m => (vertices q).mp m)).symm

def stream (I : Inputs) (d : Bool) := markers (source I d) (source I (!d))

theorem stream_correct {I : Inputs} (legal : I.Legal) (d : Bool) :
    ∀ᶠ t in levels, CandidateSpec I d (stream I d) t := by
  filter_upwards [supported I.points,tests I.points] with t sup h
  obtain ⟨hs,C,hc⟩ := sup
  let J := evaluated t I
  have inc := Tie.confined (Tie.guards t.1) (I:=I) (Finset.Subset.refl _)
  have good := hs.legal (Finset.Subset.refl _) legal
  have eq : J = _ := paint t I C hc
  have ok : J.Legal := by rw [eq];exact C.legal inc good _
  have gp : GeneralPosition J.points := by rw [eq];exact C.gp inc good _
  have dis : Disjoint J.left.toFinset J.right.toFinset := by rw [eq];exact C.disjoint inc _
  apply markers_spec h (source_pool I d) (source_pool I (!d)) (source_eval ..) (source_eval ..)
  · cases d
    · exact ok
    exact ⟨ok.2,ok.1⟩
  · cases d
    · exact gp
    rw [Finset.union_comm];exact gp
  cases d
  · exact dis
  exact dis.symm

end Ray
end DCH.Unified.Merger.MergerInit
