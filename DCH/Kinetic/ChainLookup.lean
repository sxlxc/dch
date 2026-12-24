module

public import DCH.Kinetic.ChainLinks
public import DCH.JoinDelete.Join

/-! Search the descending vertex chain by abscissa or event time.
At expiration equality the search returns the newly active line. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic.ChainTree

open Merger Envelope Tournament Cslib.Algorithms.Lean

def xAt (p : Point) (r : Neighbors) := decide (r.point.1 ≤ p.1)

def Descending (xs : List Neighbors) := xs.Pairwise (fun a b => b.point.1 < a.point.1)

theorem xAt_mono {xs p} (h : Descending xs) : MonotoneTest (xAt p) xs :=
  h.imp (fun lt ha => decide_eq_true (lt.le.trans (of_decide_eq_true ha)))

theorem find_at {l r : List Neighbors} {p : Neighbors} (ordered : Descending (l++p::r)) :
    (l++p::r).find? (xAt p.point) = some p := by
  have prev := (List.pairwise_append.mp ordered).2.2
  have skip : l.find? (xAt p.point) = none := List.find?_eq_none.mpr fun x mem hit =>
    (prev x mem p (by simp)).not_ge (of_decide_eq_true hit)
  simp [xAt,skip,List.find?_append]

theorem lookup_at {s : Root Neighbors} {l r : List Neighbors} {p : Neighbors}
    (src : sequence (some s) = l++p::r) (sorted : Descending (sequence (some s))) :
    findLeaf (xAt p.point) s.tree = p := by
  apply search_ok _ _ (xAt_mono sorted)
  change (sequence (some s)).find? _ = _
  rw [src] at sorted ⊢
  exact find_at sorted

theorem rewrite_at {s : Root Neighbors} {l r : List Neighbors} {p : Neighbors}
    (src : sequence (some s) = l++p::r) (sorted : Descending (sequence (some s))) (new : List Neighbors) :
    sequence (replace s (xAt p.point) new).1 = l++new++r := by
  obtain ⟨⟨l',r',eq,out⟩,_⟩ := replace_ok s (xAt p.point) new
  rw [lookup_at src sorted,src] at eq
  rw [src] at sorted
  have past := (List.pairwise_append.mp sorted).2.2
  have future := (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1
  obtain ⟨rfl,_,rfl⟩ := (List.append_cons_inj_of_notMem (fun h => (past p h p (by simp)).false)
    (fun h => (future p h).false)).mp eq
  exact out

def TreeRep (s : Option (Root Neighbors)) (S : Finset Point) := sequence s = chainRecords S

theorem stored {S : Finset Point} {p : Point} (mem : p ∈ upperVertices S) :
    ∃ n ∈ chainRecords S, n.point = p := by
  have eq := record_points S
  have hit : p ∈ (UpperChain S).reverse := by simpa using mem
  exact List.mem_map.mp (eq ▸ hit)

theorem right_record {S : Finset Point} {t : ℝ} (a : RightAnswer S t) {n : Neighbors} (valid : n.Valid S)
    (same : n.point = a.line) : record a = (n.point,Incremental.expiry n) := by
  refine Prod.ext same.symm ?_
  change a.expires = Incremental.expiry n
  cases h : n.prev with
  | none =>
    simpa [Incremental.expiry,h] using forever_of_first a (same ▸
      (by simpa [h] using valid.prev_ok : ∀ p ∈ upperVertices S, n.point.1 ≤ p.1))
  | some l =>
    simpa [Incremental.expiry,h] using expires_edge
      (by simpa [h] using valid.prev_ok : Adjacent (upperVertices S) l n.point) a same.symm

def seek (s : Option (Root Neighbors)) (u : ℝ) : TimeM ℕ (Option Record) :=
  match s with
  | none => ⟨none,1⟩
  | some t =>
    let n := findLeaf (fun v => decide (↑u < Incremental.expiry v)) t.tree
    ⟨some (n.point,Incremental.expiry n),3*t.height+3⟩

theorem seek_ok {s S} (rep : TreeRep s S) (u : ℝ) :
    SeekOK S u (seek s u).ret ∧ (seek s u).time ≤ 3*(S.card+1).log2+3 := by
  cases s with
  | none =>
    have emp : S = ∅ := by
      by_contra! non
      obtain ⟨a⟩ := rightAnswer_exists S non u
      obtain ⟨n,mem,_⟩ := stored (a.rightActive.vertex a.stored)
      change [] = chainRecords S at rep
      rw [←rep] at mem
      contradiction
    exact ⟨⟨by simp [seek,emp],fun a h => nomatch h⟩,by change 1 ≤ _; omega⟩
  | some tree =>
    have src : items tree.tree = chainRecords S := rep
    have non : (items tree.tree) ≠ [] := by
      intro eq
      have := (size_bounds tree.tree).1
      rw [eq] at this
      simp at this
    have hn : S.Nonempty := by
      obtain ⟨n,mem⟩ := List.exists_mem_of_ne_nil _ non
      exact ⟨_,upperVertices_subset _ (record_valid (src ▸ mem)).vertex⟩
    obtain ⟨a⟩ := rightAnswer_exists S hn u
    obtain ⟨n,mem,line⟩ := stored (a.rightActive.vertex a.stored)
    let test (v : Neighbors) := decide (↑u < Incremental.expiry v)
    have iffFor (v) (vh : v ∈ items tree.tree) : test v = true ↔ xAt n.point v = true := by
      change decide (↑u < Incremental.expiry v) = true ↔ decide (v.point.1 ≤ n.point.1) = true
      rw [decide_eq_true_iff,decide_eq_true_iff,line]
      exact Incremental.expiry_test (record_valid (src ▸ vh)) a
    obtain ⟨l,r,shape⟩ := List.append_of_mem (src.symm ▸ mem)
    have sort : Descending (items tree.tree) := src ▸ record_order S
    have hit : (items tree.tree).find? test = some n := by
      have same : (items tree.tree).find? test = (items tree.tree).find? (xAt n.point) :=
        List.find?_congr (fun v vh => Bool.eq_iff_iff.mpr (iffFor v vh))
      exact same.trans (shape ▸ find_at (shape ▸ sort))
    have mono : MonotoneTest test (items tree.tree) :=
      (xAt_mono (p := n.point) sort).imp_of_mem
        (fun {a b} ma mb h pass => (iffFor b mb).2 (h ((iffFor a ma).1 pass)))
    have found := search_ok test tree.tree mono n hit
    have output : (seek (some tree) u).ret = some (record a) := by
      change some ((findLeaf test tree.tree).point,Incremental.expiry (findLeaf test tree.tree)) = _
      rw [found,right_record a (record_valid mem) line]
    have len : (items tree.tree).length ≤ S.card := by
      have eq := congrArg List.length (record_points S)
      simp only [List.length_map,List.length_reverse,JoinDelete.chain_length] at eq
      rw [src,eq]
      exact Finset.card_le_card (fun p hp => upperVertices_subset _ (mem_vertexFinset.mp hp))
    have ht := height_le (some tree)
    change tree.height ≤ (items tree.tree).length.log2 at ht
    have le : (items tree.tree).length.log2 ≤ (S.card+1).log2 :=
      (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le (List.length_pos_iff.mpr non).ne').trans (len.trans (Nat.le_succ _)))
    exact ⟨⟨by simp [output,hn.ne_empty],fun k eq => ⟨a,Option.some.inj (output.symm.trans eq)⟩⟩,
      by change 3*tree.height+3 ≤ _; omega⟩

end DCH.Kinetic.ChainTree
