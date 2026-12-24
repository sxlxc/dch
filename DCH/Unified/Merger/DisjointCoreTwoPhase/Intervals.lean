module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Paths
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Packet
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Direct
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap)
open scoped Classical

variable {x : Data} {h : Heap} {b : Bool} {xs vs ys : List Loc}

private theorem snoc (xs : List Loc) (v : Loc) : last (xs ++ [v]) = .ptr v.addr := by
  simp [last,List.getLast?_append,DCH.Unified.JoinDelete.optPtr]

private theorem prefixPath (live : Live x h b) (eq : x.lane b = xs ++ ys) :
    Path h true .nil (last xs) (points x b true xs).reverse := by
  induction xs using List.reverseRecOn generalizing ys with
  | nil => exact .done
  | append_singleton xs v ih =>
    have e : x.lane b = xs ++ v :: ys := by simpa using eq
    obtain ⟨r,lk,_,p,a,o,_⟩ := live.row e
    obtain ⟨pay,pt⟩ := live.payload (v:=v) (by simp [e]) p o true
    rw [snoc,points,List.map_append,List.reverse_append,List.map_singleton,
      List.reverse_singleton,List.singleton_append]
    exact .step (by simp) lk pay pt (show Path h true .nil (r 3) _ by rw [a];exact ih e)

private theorem suffixPath (live : Live x h b) (eq : x.lane b = xs ++ ys) :
    Path h false .nil (first ys) (points x b false ys) := by
  induction ys generalizing xs with
  | nil => exact .done
  | cons v ys ih =>
    obtain ⟨r,lk,n,p,_,o,_⟩ := live.row eq
    obtain ⟨pay,pt⟩ := live.payload (v:=v) (by simp [eq]) p o false
    exact .step (by simp) lk pay pt (show Path h false .nil (r 1) _ by
      rw [n];exact ih (xs:=xs++[v]) (by simpa using eq))

/-- The exclusive stop is the first locator of the remaining suffix. -/
theorem Live.forward (live : Live x h b) (eq : x.lane b = xs ++ vs ++ ys) :
    Path h false (first ys) (first (vs ++ ys)) (points x b false vs) := by
  induction vs generalizing xs with
  | nil => exact .done
  | cons v vs ih =>
    have e : x.lane b = xs ++ v :: (vs ++ ys) := by simpa using eq
    obtain ⟨r,lk,n,p,_,o,_⟩ := live.row e
    obtain ⟨pay,pt⟩ := live.payload (v:=v) (by simp [e]) p o false
    have ne : first (v :: (vs ++ ys)) ≠ first ys := by
      intro same
      have full := suffixPath live e
      rw [same] at full
      have len := full.unique_length (suffixPath live eq)
      simp [points] at len
      omega
    exact .step ne lk pay pt (show Path h false (first ys) (r 1) _ by
      rw [n];exact ih (xs:=xs++[v]) (by simpa using eq))

/-- The same locator interval supports a backwards ray and the fusion
collector. Only the collector needs the original, unsampled vertices. -/
theorem Live.backward (live : Live x h b) (eq : x.lane b = xs ++ vs ++ ys) :
    Path h true (last xs) (last (xs ++ vs)) (points x b true vs).reverse ∧
    Candidate.Segment h (last xs) (last (xs ++ vs)) vs.reverse := by
  induction vs using List.reverseRecOn generalizing ys with
  | nil => rw [List.append_nil];exact ⟨.done,.done⟩
  | append_singleton vs v ih =>
    have e : x.lane b = (xs ++ vs) ++ v :: ys := by simpa using eq
    obtain ⟨r,lk,_,p,a,o,_⟩ := live.row e
    have mem : v ∈ x.lane b := by simp [e]
    obtain ⟨pay,pt⟩ := live.payload mem p o true
    have ne : Word.ptr v.addr ≠ last xs := by
      intro same
      have full := prefixPath live eq
      rw [← List.append_assoc,snoc,same] at full
      have len := full.unique_length (prefixPath live (xs:=xs) (ys:=(vs ++ [v]) ++ ys)
        (by simpa using eq))
      simp [points] at len
      omega
    obtain ⟨path,seg⟩ := ih e
    rw [← List.append_assoc,snoc,points,List.map_append,List.reverse_append,
      List.map_singleton,List.reverse_singleton,List.singleton_append,
      List.reverse_append,List.reverse_singleton,List.singleton_append]
    exact ⟨.step ne lk pay pt (show Path h true (last xs) (r 3) _ by rwa [a]),
      .step ne lk a p ⟨_,live.cache v mem,rfl⟩ seg⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase.Direct
