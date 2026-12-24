module

public import DCH.Merger.Machine.BridgeEventPlan
public import DCH.Merger.Machine.BridgeInstall

/-! The event's views, source guard roots and bounded bypass directories
suffice to execute the computed global union edge. The views are
obtained by cutting the actual referenced linked occurrence. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine FingerTree.Code SourceSplice
open scoped Classical

theorem cut_at {S : Finset Point} {pre post : List Cell} {q : Cell}
    (full : (pre++q::post).map Cell.point=UpperChain S) :
    cutL S q.point=(pre++[q]).map Cell.point ∧ cutR S q.point=(q::post).map Cell.point := by
  have ord := upperChain_increasing S
  rw [←full,List.map_append,List.map_cons,List.pairwise_append] at ord
  obtain ⟨_,after,before⟩ := ord
  obtain ⟨above,_⟩ := List.pairwise_cons.mp after
  have lower (p) (hp : p∈pre.map Cell.point) := before p hp q.point List.mem_cons_self
  have l₁ : (pre.map Cell.point).filter (fun p => decide (p.1≤q.point.1))=pre.map Cell.point :=
    List.filter_eq_self.mpr (fun p hp => decide_eq_true (lower p hp).le)
  have l₂ : (post.map Cell.point).filter (fun p => decide (p.1≤q.point.1))=[] :=
    List.filter_eq_nil_iff.mpr (fun p hp => by simp [(above p hp).not_ge])
  have r₁ : (pre.map Cell.point).filter (fun p => decide (q.point.1≤p.1))=[] :=
    List.filter_eq_nil_iff.mpr (fun p hp => by simp [(lower p hp).not_ge])
  have r₂ : (post.map Cell.point).filter (fun p => decide (q.point.1≤p.1))=post.map Cell.point :=
    List.filter_eq_self.mpr (fun p hp => decide_eq_true (above p hp).le)
  simp [cutL,cutR,cutVertices,←full,l₁,l₂,r₁,r₂]

def namedTape {S : Finset Point} {points : List Point} (chain : BaseChain S points) (side : Bool)
    (extra xs : List Cell) (unique : (xs.map Cell.addr).Nodup) (pts : xs.map Cell.point=points) : Tape chain.search side :=
  by subst points;exact sourceTape side extra xs unique chain

theorem named_raw {S : Finset Point} {points : List Point} (base : BaseChain S points) (side : Bool)
    (extra xs : List Cell) (unique : (xs.map Cell.addr).Nodup) (pts : xs.map Cell.point=points) :
    (namedTape base side extra xs unique pts).raw=onSide side extra xs ∧
      (namedTape base side extra xs unique pts).fence=.ptr (atCell xs (lastIndex xs side)).addr := by
  subst points;exact ⟨rfl,rfl⟩

theorem named_valid {S : Finset Point} {points : List Point} (base : BaseChain S points) (side : Bool)
    (extra xs : List Cell) (unique : (xs.map Cell.addr).Nodup) (pts : xs.map Cell.point=points)
    {h : Storage} {root} (thread : Thread h root (if side then extra++xs else xs++extra)) :
    (namedTape base side extra xs unique pts).Valid h := by subst points;exact sourceTape_rows side extra xs unique base thread

/-- The proof-side list is the actual source at its facing shell.
At runtime the caller passes two pointers, the shell and its header. -/
structure FacingRow (h : Storage) (S : Finset Point) (side : Bool) (q : Point) where
  xs : List Cell
  extra : List Cell
  base : ℕ
  root : ℕ
  pts : xs.map Cell.point=(if side then cutR S q else cutL S q)
  unique : (xs.map Cell.addr).Nodup
  thread : Thread h root (if side then extra++xs else xs++extra)
  tip : (atCell xs (lastIndex xs side)).addr=base
  coord : (atCell xs (lastIndex xs side)).point=q
  ne : xs≠[]

theorem chosenChain (S : Finset Point) (side : Bool) (q : Point) : BaseChain (if side then cutR S q else cutL S q).toFinset (if side then cutR S q else cutL S q) := by
  cases side <;> exact cut_chain S _

def FacingRow.tape {h S side q} (v : FacingRow h S side q) : Tape (chosenChain S side q).search side :=
  namedTape (chosenChain S side q) side v.extra v.xs v.unique v.pts

theorem FacingRow.data {h S side q} (v : FacingRow h S side q) :
    v.tape.Valid h ∧ (∀ i,v.tape.cell i=atCell v.xs i) ∧ v.tape.fence=.ptr v.base ∧ (chosenChain S side q).search.length=v.xs.length := by
  have eq := named_raw (chosenChain S side q) side v.extra v.xs v.unique v.pts
  refine ⟨named_valid _ _ _ _ _ _ v.thread,fun i => ?_,eq.2.trans (congrArg Word.ptr v.tip),?_⟩
  · change ((namedTape _ _ _ _ _ _).raw i).point=_
    rw [eq.1];rfl
  · change (if side then cutR S q else cutL S q).length=v.xs.length
    rw [←v.pts,List.length_map]

theorem facing_row {h : Storage} {S : Finset Point} {root : ℕ} {pre post : List Cell} {q : Cell}
    (thread : Thread h root (pre++q::post)) (full : (pre++q::post).map Cell.point=UpperChain S) (side : Bool) :
    ∃ v : FacingRow h S side q.point,v.base=q.addr ∧ v.root=root ∧ (if side then v.extra++v.xs else v.xs++v.extra)=pre++q::post := by
  have nodup := (List.nodup_cons.mp thread.unique).2
  have cut := cut_at full
  cases side with
  | false =>
    have shape : pre++[q]++post=pre++q::post := by simp
    have unique : ((pre++[q]).map Cell.addr).Nodup := (List.nodup_append.mp (by simpa [List.map_append] using nodup : ((pre++[q]).map Cell.addr++post.map Cell.addr).Nodup)).1
    have last_ : atCell (pre++[q]) (lastIndex (pre++[q]) false)=q := by simp [atCell,lastIndex]
    exact ⟨⟨pre++[q],post,q.addr,root,cut.1.symm,unique,shape ▸ thread,congrArg Cell.addr last_,congrArg Cell.point last_,by simp⟩,rfl,rfl,shape⟩
  | true =>
    have unique : ((q::post).map Cell.addr).Nodup := (List.nodup_append.mp (by simpa [List.map_append] using nodup : (pre.map Cell.addr++(q::post).map Cell.addr).Nodup)).2.1
    exact ⟨⟨q::post,pre,q.addr,root,cut.2.symm,unique,thread,rfl,rfl,by simp⟩,rfl,rfl,rfl⟩

end DCH.Merger.Physical.BridgeCode
