module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Index.Sweep
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Index
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion
open DCH.Unified.JoinDelete Cleanup

open Refine MergerCharges
open FingerTree24Mut (Step)

open SymbolicApply

open DisjointCoreTwoPhase.Direct

variable {x : Data} {h : Heap} {b : Bool} {τ : Params} {S T : Finset Point}
    {D : Finset Shortcut} {e f : EdgeEquality T S D} {u v : Loc}
    {vs pre post : List Loc}

private theorem order (chain : ChainAt (x.lane b) τ T) :
    (x.lane b).Pairwise (fun a d => (a.eval τ).1 < (d.eval τ).1) := by
  have ord := upperChain_increasing T
  rw [← chain.order,List.pairwise_map] at ord
  exact ord

private theorem vertex (chain : ChainAt (x.lane b) τ T) (a : Loc) (m : a ∈ x.lane b) :
    a.eval τ ∈ upperVertices T := by
  rw [← mem_upperChain,← chain.order]
  exact List.mem_map_of_mem m

theorem span_between (live : PinnedLane x h b) (chain : ChainAt (x.lane b) τ T)
    (lane : x.lane b = pre ++ vs ++ post) :
    Span h (first post) (first (vs ++ post)) vs := by
  induction vs generalizing pre with
  | nil => exact .nil
  | cons p ps ih =>
    have eq : x.lane b = pre ++ p::(ps ++ post) := by
      rw [lane,List.append_assoc,List.cons_append]
    obtain ⟨_,rd,next,ca,_⟩ := live.links _ _ _ eq
    refine Span.cons ⟨_,rd,next,ca⟩ ?_ (ih (pre:=pre++[p]) (by simpa using eq))
    cases post with
    | nil => simp [first,front,optPtr]
    | cons q qs =>
      intro same
      have id := Word.ptr.inj (show Word.ptr p.addr = .ptr q.addr from same)
      obtain ⟨_,ra,_,cb,_⟩ := live.links (pre++p::ps) q qs lane
      rw [←id,rd] at ra
      obtain rfl := Option.some.inj ra
      have addr := Word.ptr.inj (cb.symm.trans ca)
      have same := Scan.cache_eq (live.caches q (by simp [lane])) (v:=p.point)
        (by rw [addr];exact live.caches p (by simp [lane]))
      have ord := order chain
      rw [lane,List.pairwise_append] at ord
      have lt := ord.2.2 p (by simp) q (by simp)
      simp only [Loc.eval,same,lt_self_iff_false] at lt

theorem same_list (chain : ChainAt (x.lane b) τ T) {as bs : List Loc}
    (left : as ⊆ x.lane b) (right : bs ⊆ x.lane b)
    (eq : as.map (Loc.eval τ) = bs.map (Loc.eval τ)) : as = bs := by
  apply List.ext_getElem (by simpa using congrArg List.length eq)
  intro i hi hj
  have e := congrArg (fun vs => vs[i]?) eq
  simp only [List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,
    Option.map_some,Option.some.injEq] at e
  obtain ⟨j,ltj,ea⟩ := List.mem_iff_getElem.mp (left (List.getElem_mem hi))
  obtain ⟨k,hk,eb⟩ := List.mem_iff_getElem.mp (right (List.getElem_mem hj))
  rw [←ea,←eb] at e ⊢
  rcases lt_trichotomy j k with lt|rfl|gt
  · exact ((chain.lt ltj hk lt).ne (congrArg Prod.fst e)).elim
  · rfl
  exact ((chain.lt hk ltj gt).ne (congrArg Prod.fst e.symm)).elim

theorem equality_interval (live : PinnedLane x h b) (chain : ChainAt (x.lane b) τ T)
    (left : u.eval τ = e.r) (right : v.eval τ = f.l)
    (lo : u ∈ x.lane b) (hi : v ∈ x.lane b) (width : e.point.1 ≤ f.point.1)
    (mem : vs ⊆ x.lane b)
    (eq : vs.map (Loc.eval τ) = closedPart (UpperChain T) e.point.1 f.point.1) :
    ∃ row, h.lookup v.addr = some row ∧ Span h (row 1) (.ptr u.addr) vs := by
  obtain ⟨pre,rest,a⟩ := List.append_of_mem lo
  obtain ⟨before,post,c⟩ := List.append_of_mem hi
  obtain ⟨row,lk,next,_⟩ := live.links _ _ _ c
  have ha := order chain
  have hc := ha
  rw [a,List.pairwise_append] at ha
  rw [c,List.pairwise_append] at hc
  have below (d) (m : d ∈ pre) : (d.eval τ).1 < e.point.1 := by
    have lt := ha.2.2 d m u List.mem_cons_self
    rw [left] at lt
    by_contra! ge
    exact lt.not_ge (e.edge.2.2.2 _ (vertex chain d (by simp [a,m])) (e.column.1.trans_le ge))
  have above (d) (m : d ∈ post) : f.point.1 < (d.eval τ).1 := by
    have lt := (List.pairwise_cons.mp hc.2.1).1 d m
    rw [right] at lt
    exact f.column.2.trans_le (f.edge.2.2.2 _ (vertex chain d (by simp [c,m])) lt)
  have after (d) (m : d ∈ u::rest) : e.point.1 < (d.eval τ).1 := by
    rcases List.mem_cons.mp m with rfl|m
    · rw [left];exact e.column.2
    exact e.column.2.trans (by rw [← left];exact (List.pairwise_cons.mp ha.2.1).1 d m)
  have prior (d) (m : d ∈ before ++ [v]) : (d.eval τ).1 < f.point.1 := by
    rcases List.mem_append.mp m with m|m
    · exact lt_trans (hc.2.2 d m v List.mem_cons_self) (by rw [right];exact f.column.1)
    rw [List.mem_singleton.mp m,right];exact f.column.1
  have split : pre ++ u::rest = (before ++ [v]) ++ post := by simpa only
    [List.append_assoc,List.singleton_append] using a.symm.trans c
  obtain ⟨ws,join,tail⟩ : ∃ ws, before ++ [v] = pre ++ ws ∧ u::rest = ws ++ post := by
    rcases List.append_eq_append_iff.mp split with ok|⟨ws,eq,tail⟩
    · exact ok
    cases ws with
    | nil => exact ⟨[],by simpa using eq.symm,by simpa using tail.symm⟩
    | cons d ds =>
      have p := below d (by rw [eq];simp)
      have q := above d (by rw [tail];simp)
      exact (p.not_ge (width.trans q.le)).elim
  have lane : x.lane b = pre ++ ws ++ post := by rw [a,tail,List.append_assoc]

  have path := span_between live chain lane
  rw [←tail,←next] at path
  refine ⟨row,lk,?_⟩
  suffices vs = ws by rw [this];exact path
  refine same_list chain mem (by rw [lane];intro q m; simp [m]) (eq.trans ?_)
  symm
  rw [closedPart,← chain.order,lane,List.map_append,List.map_append,List.filter_append,List.filter_append]
  have l : closedPart (pre.map (Loc.eval τ)) e.point.1 f.point.1 = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro d m
    obtain ⟨d,md,rfl⟩ := List.mem_map.mp m
    simp [(below d md).not_ge]
  have r : closedPart (post.map (Loc.eval τ)) e.point.1 f.point.1 = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro d m
    obtain ⟨d,md,rfl⟩ := List.mem_map.mp m
    simp [(above d md).not_ge]
  have mid : closedPart (ws.map (Loc.eval τ)) e.point.1 f.point.1 = ws.map (Loc.eval τ) := by
    apply List.filter_eq_self.mpr
    intro d m
    obtain ⟨d,md,rfl⟩ := List.mem_map.mp m
    exact decide_eq_true ⟨(after d (by rw [tail];simp [md])).le,(prior d (by rw [join];simp [md])).le⟩
  unfold closedPart at l r mid
  rw [l,r,mid,List.nil_append,List.append_nil]

end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Index
