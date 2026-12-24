module
public import DCH.Unified.Merger.TwoPhaseEngine.PinnedLane
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : ReachableScan D r I J K G u b flip p xs f s}


open Direct
namespace PinnedLane
variable {x : Data} {h : Heap} {vs pre mid post ys xs : List Loc}

private theorem snoc (xs : List Loc) (v : Loc) : last (xs ++ [v]) = .ptr v.addr := by
  simp [last,List.getLast?_append,DCH.Unified.JoinDelete.optPtr]

private theorem prefixPath (live : PinnedLane x h b) (eq : x.lane b = xs ++ ys) :
    Path h true .nil (last xs) (samplesAt x h b true xs).reverse := by
  induction xs using List.reverseRecOn generalizing ys with
  | nil => exact .done
  | append_singleton xs v ih =>
    have e : x.lane b = xs ++ v :: ys := by simpa using eq
    obtain ⟨r,lk,_,p,a,o⟩ := live.links _ _ _ e
    obtain ⟨pay,pt⟩ := live.view_payload (v:=v) (by simp [e]) lk p o true
    rw [snoc,samplesAt,List.map_append,List.reverse_append,List.map_singleton,
      List.reverse_singleton,List.singleton_append]
    exact .step (by simp) lk pay pt (show Path h true .nil (r 3) _ by rw [a];exact ih e)

private theorem suffixPath (live : PinnedLane x h b) (eq : x.lane b = xs ++ ys) :
    Path h false .nil (first ys) (samplesAt x h b false ys) := by
  induction ys generalizing xs with
  | nil => exact .done
  | cons v ys ih =>
    obtain ⟨r,lk,n,p,_,o⟩ := live.links _ _ _ eq
    obtain ⟨pay,pt⟩ := live.view_payload (v:=v) (by simp [eq]) lk p o false
    exact .step (by simp) lk pay pt (show Path h false .nil (r 1) _ by
      rw [n];exact ih (xs:=xs++[v]) (by simpa using eq))

/-- The exclusive stop is the first locator of the remaining suffix. -/
theorem forward (live : PinnedLane x h b) (eq : x.lane b = xs ++ vs ++ ys) :
    Path h false (first ys) (first (vs ++ ys)) (samplesAt x h b false vs) := by
  induction vs generalizing xs with
  | nil => exact .done
  | cons v vs ih =>
    have e : x.lane b = xs ++ v :: (vs ++ ys) := by simpa using eq
    obtain ⟨r,lk,n,p,_,o⟩ := live.links _ _ _ e
    obtain ⟨pay,pt⟩ := live.view_payload (v:=v) (by simp [e]) lk p o false
    have ne : first (v :: (vs ++ ys)) ≠ first ys := by
      intro same
      have full := suffixPath live e
      rw [same] at full
      have len := full.unique_length (suffixPath live eq)
      simp [samplesAt] at len
      omega
    exact .step ne lk pay pt (show Path h false (first ys) (r 1) _ by
      rw [n];exact ih (xs:=xs++[v]) (by simpa using eq))

/-- The same locator interval supports a backwards ray and the fusion
collector. Only the collector needs the original, unsampled vertices. -/
theorem backward (live : PinnedLane x h b) (eq : x.lane b = xs ++ vs ++ ys) :
    Path h true (last xs) (last (xs ++ vs)) (samplesAt x h b true vs).reverse ∧
    Candidate.Segment h (last xs) (last (xs ++ vs)) vs.reverse := by
  induction vs using List.reverseRecOn generalizing ys with
  | nil => rw [List.append_nil];exact ⟨.done,.done⟩
  | append_singleton vs v ih =>
    have e : x.lane b = (xs ++ vs) ++ v :: ys := by simpa using eq
    obtain ⟨r,lk,_,p,a,o⟩ := live.links _ _ _ e
    have mem : v ∈ x.lane b := by simp [e]
    obtain ⟨pay,pt⟩ := live.view_payload mem lk p o true
    have ne : Word.ptr v.addr ≠ last xs := by
      intro same
      have full := prefixPath live eq
      rw [← List.append_assoc,snoc,same] at full
      have len := full.unique_length (prefixPath live (xs:=xs) (ys:=(vs ++ [v]) ++ ys)
        (by simpa using eq))
      simp [samplesAt] at len
      omega
    obtain ⟨path,seg⟩ := ih e
    rw [← List.append_assoc,snoc,samplesAt,List.map_append,List.reverse_append,
      List.map_singleton,List.reverse_singleton,List.singleton_append,
      List.reverse_append,List.reverse_singleton,List.singleton_append]
    exact ⟨.step ne lk pay pt (show Path h true (last xs) (r 3) _ by rwa [a]),
      .step ne lk a p (by obtain ⟨_,rd,px,_⟩ := live.caches v mem;exact ⟨_,rd,px⟩) seg⟩


theorem cursors {a c : Loc} (lane : PinnedLane x h b)
    (eq : x.lane b = pre ++ a :: (mid ++ c :: post)) :
    Direct.Cursors h (.ptr a.addr) (.ptr c.addr)
      (samplesAt x h b true (mid ++ [c])) (samplesAt x h b false (a::mid)) := by
  have left := (lane.backward (xs:=pre ++ [a]) (vs:=mid ++ [c]) (ys:=post)
    (by simpa using eq)).1
  have right := lane.forward (xs:=pre) (vs:=a::mid) (ys:=c::post) (by simpa using eq)
  rw [← List.append_assoc,snoc,snoc] at left
  exact ⟨left,right⟩

end PinnedLane

end DCH.Unified.Merger.TwoPhaseEngine
