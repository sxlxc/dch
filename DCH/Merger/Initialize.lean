module

public import DCH.Merger.InteriorScan
public import DCH.Merger.Splice
import Mathlib.Tactic

/-! # Initialize point-certificate geometry from the input chains

One pass attaches predecessor and successor to each original point. The
inside classification then drops the excluded origins by merging the two
ordered streams. On retained records, both outgoing ray directions use only
the immediate neighbors of the original chain.
-/

@[expose] public section
noncomputable section
namespace DCH.Merger.Overlay
open Set
open scoped Classical

def records (prev : Option Point) : List Point → List Neighbors
  | [] => []
  | p::xs => ⟨prev,p,xs.head?⟩ :: records (some p) xs

@[simp] theorem records_points (prev : Option Point) (P : List Point) :
    (records prev P).map Neighbors.point = P := by induction P generalizing prev <;> simp_all [records]

private theorem records_valid_aux {S : Finset Point} (pre xs : List Point)
    (h : BaseChain S (pre ++ xs)) : ∀ n ∈ records pre.getLast? xs, n.Valid S := by
  induction xs generalizing pre with
  | nil => simp [records]
  | cons p xs ih =>
    intro n hn
    rcases List.mem_cons.mp hn with rfl | htail
    · exact links_valid h
    · apply ih (pre++[p]) (by simpa [List.append_assoc] using h)
      simpa using htail

theorem records_valid {S : Finset Point} {L : List Point} (base : BaseChain S L) :
    ∀ n ∈ records none L, n.Valid S := records_valid_aux [] L (by simpa using base)

def thin (N : List Neighbors) (P : List Point) : List Neighbors :=
  match N,P with
  | [],_ | _::_,[] => []
  | n::ns,p::ps => if n.point=p then n::thin ns ps else thin ns (p::ps)
termination_by N.length

private theorem thin_spec (N : List Neighbors) (P : List Point)
    (hn : (N.map Neighbors.point).Nodup) (hp : P.Sublist (N.map Neighbors.point)) :
    (thin N P).map Neighbors.point = P ∧ (thin N P).Sublist N := by
  cases N with
  | nil => have := hp.length_le; simp_all [thin]
  | cons n N =>
    cases P with
    | nil => simp [thin]
    | cons p P =>
      simp only [List.map_cons,List.nodup_cons] at hn
      change (p::P).Sublist (n.point::(N.map Neighbors.point)) at hp
      cases hp with
      | cons _ hp =>
        have ne : n.point ≠ p := fun h => hn.1 (h ▸ hp.mem (by simp))
        obtain ⟨a,b⟩ := thin_spec N (p::P) hn.2 hp
        simp [thin,ne,a,b.cons n]
      | cons_cons _ hp =>
        obtain ⟨a,b⟩ := thin_spec N P hn.2 hp
        simp [thin,a,b]
termination_by N.length

def localProbe (n : Neighbors) (right : Bool) : Probe :=
  ⟨n.point,if right then n.prev.map (fun q => edgeSlope q n.point)
    else n.next.map (fun q => edgeSlope n.point q),right⟩

private theorem localProbe_correct {S T : Finset Point} {n : Neighbors}
    (hn : n.Valid S) (c : PointCertificate S T ∅) (eq : n.point = c.origin) (right : Bool)
    (chain : ∀ q ∈ S, q ∈ upperVertices S) : localProbe n right = probeOf c right := by
  have left : n.prev.map (fun q => edgeSlope q n.point) = c.rays.toLeft := by
    cases hp : n.prev with
    | none =>
      have h := hn.prev_ok
      rw [hp] at h
      cases slope : c.rays.toLeft with
      | none => rfl
      | some m =>
        have src := c.rays.leftEdge
        rw [slope] at src
        obtain ⟨q,hq,hx,_⟩ := src.1
        exact (hx.not_ge (eq ▸ h q (chain q hq))).elim
    | some q =>
      have h := hn.prev_ok
      rw [hp] at h
      simp [c.rays.left_of_adjacent (eq ▸ h : Adjacent (upperVertices S) q c.origin),eq]
  have next : n.next.map (fun q => edgeSlope n.point q) = c.rays.toRight := by
    cases hp : n.next with
    | none =>
      have h := hn.next_ok
      rw [hp] at h
      cases slope : c.rays.toRight with
      | none => rfl
      | some m =>
        have src := c.rays.rightEdge
        rw [slope] at src
        obtain ⟨q,hq,hx,_⟩ := src.1
        exact (hx.not_ge (eq ▸ h q (chain q hq))).elim
    | some q =>
      have h := hn.next_ok
      rw [hp] at h
      simp [c.rays.right_of_adjacent (eq ▸ h : Adjacent (upperVertices S) c.origin q),eq]
  rw [eq] at left next
  cases right <;> simp [localProbe,probeOf,eq,left,next]

theorem origin_filter_aux {S T : Finset Point} (P : List Point)
    (hs : ∀ p ∈ P, p ∈ upperVertices S) :
    ((P.filterMap PointCertificate.candidate : List (PointCertificate S T ∅)).map
      (fun c => c.origin)) = P.filter (fun p => decide (p ∈ interior (upperClosure T))) := by
  have same : clippedRegion (upperClosure T) ∅ = upperClosure T := by simp [clippedRegion]
  induction P with
  | nil => simp
  | cons p P ih =>
    have tail := ih (fun q hm => hs q (List.mem_cons_of_mem _ hm))
    by_cases inside : p ∈ interior (upperClosure T)
    · have hex := PointCertificate.exists_at (hs p (by simp)) (same.symm ▸ inside :
        p ∈ interior (clippedRegion (upperClosure T) ∅))
      simp [PointCertificate.candidate,hex,hex.choose_spec,inside,tail]
    · have hn : ¬ ∃ c : PointCertificate S T ∅, c.origin = p := by
        rintro ⟨c,rfl⟩
        exact inside (same ▸ c.inside)
      simp [PointCertificate.candidate,hn,inside,tail]

private theorem map_probe_congr {S T : Finset Point} (N : List Neighbors)
    (cs : List (PointCertificate S T ∅)) (valid : ∀ n ∈ N, n.Valid S)
    (chain : ∀ q ∈ S, q ∈ upperVertices S)
    (origins : N.map Neighbors.point = cs.map (fun c => c.origin)) (right : Bool) :
    N.map (fun n => localProbe n right) = cs.map (fun c => probeOf c right) := by
  induction N generalizing cs with
  | nil => simpa using (show cs = [] from by simpa using origins.symm)
  | cons n N ih =>
    cases cs with
    | nil => simp at origins
    | cons c cs =>
      obtain ⟨eq,rest⟩ := List.cons.inj origins
      exact congrArg₂ List.cons (localProbe_correct (valid _ (by simp)) c eq right chain)
        (ih cs (fun n hn => valid _ (List.mem_cons_of_mem _ hn)) rest)

/-- Build one directional list of ray intersections directly from the two
input chains. The cost counts input visits, the classification pass and the
edge/ray intersection tests of the cursor scan. -/
def initializeExits (A B : List Point) (right : Bool) : Option (List Point) × ℕ :=
  let (eligible,classification) := candidatesInside A B
  let nodes := thin (records none A) eligible
  let (out,search) := wholeScan B (nodes.map fun n => localProbe n right)
  (out,A.length+classification+search)

theorem initializeExits_correct {A B : List Point} (legal : (Inputs.mk A B).Legal)
    (right : Bool) :
    let cs := PointCertificate.candidates A.toFinset B.toFinset ∅
    let result := initializeExits A B right
    result.1 = some (cs.map (fun c => exitOf c right)) ∧ result.2 ≤ 6*A.length+2*B.length := by
  let S := A.toFinset
  let T := B.toFinset
  let cs := PointCertificate.candidates S T ∅
  have left : A = UpperChain S := legal.1
  have outer : B = UpperChain T := legal.2
  have aSorted : A.Pairwise (fun p q => p.1 < q.1) := left ▸ upperChain_increasing S
  have vertices (q : Point) : q ∈ A ↔ q ∈ upperVertices S := by rw [left,mem_upperChain]
  have base : BaseChain S A := ⟨aSorted,vertices,fun _ => List.mem_toFinset.symm⟩
  have orig : cs.map (fun c => c.origin) = A.filter (fun q => decide (q ∈ interior (upperClosure T))) := by
    change ((UpperChain S).filterMap _).map _ = _
    rw [←left]
    exact origin_filter_aux A (fun q h => (vertices q).mp h)
  have hc := candidatesInside_spec A T (aSorted.imp (fun h => h.le))
  rw [←outer] at hc
  have nodup : (records none A |>.map Neighbors.point).Nodup := by
    rw [records_points]
    exact aSorted.imp (fun {a b} (h : a.1 < b.1) (eq : a=b) => h.ne (congrArg Prod.fst eq))
  have sub : (candidatesInside A B).1.Sublist ((records none A).map Neighbors.point) := by
    rw [hc.1,records_points]; exact List.filter_sublist
  let ns := thin (records none A) (candidatesInside A B).1
  obtain ⟨np,hsub⟩ := thin_spec (records none A) _ nodup sub
  have valid (n : Neighbors) (hn : n ∈ ns) : n.Valid S :=
    records_valid_aux [] A (by simpa using base) n (hsub.mem hn)
  have hm := map_probe_congr ns cs valid (fun q h => (vertices q).mp (List.mem_toFinset.mp h))
    (np.trans (hc.1.trans orig.symm)) right
  have hscan := compute_exits T cs PointCertificate.candidates_sorted right
  rw [←outer,←hm] at hscan
  have len : cs.length ≤ A.length := by
    have hh := congrArg List.length orig
    rw [List.length_map] at hh
    exact hh.le.trans (List.length_filter_le ..)
  exact ⟨hscan.1,show A.length+(candidatesInside A B).2+(wholeScan B (ns.map
    fun n => localProbe n right)).2 ≤ _ from by have := hc.2; have := hscan.2; omega⟩

end DCH.Merger.Overlay
