module

public import DCH.IntervalTree.ResidentSeed
public import DCH.IntervalTree.SeedCapacity
import Mathlib.Tactic

/-! The actual block-envelope enumeration can be fed to the interval
tree without recomputing the hull or scanning unreported input lines. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Install
open Cslib.Algorithms.Lean BTree
open scoped Classical

def report (z : EnvelopeChunk) : Report := ⟨⟨min z.lo z.hi,z.hi,min_le_right ..⟩,z.lines⟩

def stream (h : ℕ) (chain : List Point) : List Report :=
  (labelChunks none ((chain.foldl (Chunks.push h) Chunks.empty).finish)).map report

def reports (bs : Finset (Finset Point)) (h : ℕ) : List Report :=
  bs.toList.flatMap fun B => stream h (UpperChain B)

def Report.toChunk (r : Report) : Chunk := ⟨r.range,r.lines.toFinset⟩

theorem stream_chunks (B : Finset Point) (h : ℕ) :
    ((stream h (UpperChain B)).map Report.toChunk).reverse = blockChunks B h := by
  simp [stream,report,Report.toChunk,blockChunks,EnvelopeChunk.asChunk,Function.comp_def]

theorem reports_contents (l : Layout NodeName) (bs : Finset (Finset Point)) (h : ℕ) (u : NodeName) :
    additions l (reports bs h) u = Snapshot.bucket l bs h u := by
  ext p
  rw [Snapshot.bucket_mem]
  simp only [additions,reports,List.mem_toFinset,List.mem_flatMap,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨r,⟨⟨B,hb,member⟩,home⟩,line⟩
    refine ⟨B,Finset.mem_toList.mp hb,r.toChunk,?_,home,List.mem_toFinset.mpr line⟩
    rw [←stream_chunks,List.mem_reverse]; exact List.mem_map_of_mem member
  · rintro ⟨B,hb,c,mem,home,line⟩
    rw [←stream_chunks,List.mem_reverse] at mem
    obtain ⟨r,hc,rfl⟩ := List.mem_map.mp mem
    exact ⟨r,⟨⟨B,Finset.mem_toList.mpr hb,hc⟩,home⟩,List.mem_toFinset.mp line⟩

theorem stream_lines (B : Finset Point) (h : ℕ) (pos : 0<h) :
    (stream h (UpperChain B)).flatMap Report.lines = UpperChain B := by
  simpa [stream,List.flatMap_map,List.flatMap_def,Function.comp_def,report] using (packed_envelope B h pos).1

theorem stream_nonempty (h : ℕ) (xs : List Point) (r : Report) (hr : r ∈ stream h xs) : r.lines ≠ [] := by
  have lbl (cs : List (List Point)) (prev : Option Point) (z : EnvelopeChunk) (mem : z ∈ labelChunks prev cs) : z.lines ≠ [] := by
    induction cs generalizing prev with
    | nil => contradiction
    | cons c cs ih =>
      cases c with
      | nil => exact ih prev mem
      | cons p ps =>
        rcases List.mem_cons.mp mem with rfl|sub
        · exact List.cons_ne_nil p ps
        · exact ih _ sub
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
  exact lbl _ none z hz

theorem reports_bounds (bs : Finset (Finset Point)) (h : ℕ) (pos : 0<h) :
    (∀ r ∈ reports bs h, r.lines.length ≤ 2*h) ∧
      (reports bs h).length ≤ ((reports bs h).flatMap Report.lines).length ∧
      ((reports bs h).flatMap Report.lines).length ≤ ∑ B ∈ bs, B.card := by
  refine ⟨?_,?_,?_⟩
  · intro r hr
    obtain ⟨B,_,member⟩ := List.mem_flatMap.mp hr
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp member
    exact ((packed_envelope B h pos).2 z hz).2.1.le
  · have aux (rs : List Report) (nz : ∀ r ∈ rs, r.lines ≠ []) : rs.length ≤ (rs.flatMap Report.lines).length := by
      induction rs with
      | nil => rfl
      | cons r rs ih =>
        have tail := ih (fun s hs => nz s (List.mem_cons_of_mem _ hs))
        have first := List.length_pos_iff.mpr (nz r List.mem_cons_self)
        simpa only [List.flatMap_cons,List.length_append,List.length_cons] using (by omega : rs.length+1 ≤ r.lines.length+(rs.flatMap Report.lines).length)
    exact aux _ (fun r hr => by obtain ⟨B,_,hb⟩ := List.mem_flatMap.mp hr; exact stream_nonempty h (UpperChain B) r hb)
  · have small (B : Finset Point) : (UpperChain B).length ≤ B.card := by
      have nd := (upperChain_increasing B).imp (fun h e => h.ne (congrArg Prod.fst e))
      rw [←List.toFinset_card_of_nodup nd]; exact Finset.card_le_card (fun p hp => upperVertices_subset _ (mem_upperChain.mp (List.mem_toFinset.mp hp)))
    have aux (ls : List (Finset Point)) : ((ls.flatMap (fun B => stream h (UpperChain B))).flatMap Report.lines).length ≤ (ls.map Finset.card).sum := by
      induction ls with
      | nil => rfl
      | cons b bs ih =>
        simp only [List.flatMap_cons,List.flatMap_append,stream_lines b h pos,List.length_append,List.map_cons,List.sum_cons]
        exact Nat.add_le_add (small b) ih
    simpa [reports] using aux bs.toList

theorem address_count (bs : Finset (Finset Point)) (h : ℕ) : (Snapshot.addresses bs h).length ≤ 2*(reports bs h).length := by
  have endpoint (x : EReal) : (Snapshot.endpoint x).length ≤ 1 := by unfold Snapshot.endpoint; split <;> simp
  have localBound (cs : List Chunk) :
      (cs.flatMap (fun c => Snapshot.endpoint c.range.lo ++ Snapshot.endpoint c.range.hi)).length ≤ 2*cs.length := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons]; have := endpoint c.range.lo; have := endpoint c.range.hi; omega
  have aux (ls : List (Finset Point)) :
      (ls.flatMap (fun B => (blockChunks B h).flatMap (fun c => Snapshot.endpoint c.range.lo ++ Snapshot.endpoint c.range.hi))).length ≤
        2*(ls.flatMap (fun B => stream h (UpperChain B))).length := by
    induction ls with
    | nil => rfl
    | cons B ls ih =>
      have block := localBound (blockChunks B h)
      rw [←stream_chunks] at block
      simp only [List.length_reverse,List.length_map] at block
      simp only [List.flatMap_cons,List.length_append]
      rw [←stream_chunks]
      omega
  exact aux bs.toList

def addressStream (rs : List Report) : List ℝ :=
  rs.flatMap fun r => Snapshot.endpoint r.range.lo ++ Snapshot.endpoint r.range.hi

theorem endpoints_present (bs : Finset (Finset Point)) (h : ℕ) (B : Finset Point) (hB : B ∈ bs)
    (c : Chunk) (hc : c ∈ blockChunks B h) (x : ℝ) (e : endsAt c x) : x ∈ addressStream (reports bs h) := by
  rw [←stream_chunks,List.mem_reverse] at hc
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
  refine List.mem_flatMap.mpr ⟨r,List.mem_flatMap.mpr ⟨B,Finset.mem_toList.mpr hB,hr⟩,?_⟩
  change r.range.lo = x ∨ r.range.hi = x at e
  rcases e with eq|eq <;> simp [eq,Snapshot.endpoint]

theorem addressStream_size (rs : List Report) : (addressStream rs).length ≤ 2*rs.length := by
  have endpoint (x : EReal) : (Snapshot.endpoint x).length ≤ 1 := by unfold Snapshot.endpoint; split <;> simp
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change ((Snapshot.endpoint r.range.lo ++ Snapshot.endpoint r.range.hi) ++ addressStream rs).length ≤ _
    simp only [List.length_append,List.length_cons]; have := endpoint r.range.lo; have := endpoint r.range.hi; omega

end DCH.IntervalTree.Install
