module
public import DCH.Unified.Merger.DisjointCoreWindow.ProtectedDrop
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open SymbolicApply Scrubbing TaggedLane Filter
open DCH.JoinDelete.Physical (Directory)

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b : Bool} {p : Point} {xs : List Point} {h f w saved : Heap} {s v t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc} {tab : IncidentTable}

theorem remaining_span {pre post : List Loc} {g : Heap} (graph : Graph x r g)
    (span : x.lane b = pre ++ a.pivot :: post) :
    pre ++ post ⊆ remaining x a.pivot := by
  have nd := lane_nodup graph b
  rw [span] at nd
  intro z m
  apply mem_remaining.mpr
  constructor
  · apply inAll (b:=b)
    rw [span]
    exact (List.mem_append.mp m).elim (List.mem_append_left _)
      (fun e => List.mem_append_right _ (.tail _ e))
  rintro rfl
  rcases List.mem_append.mp m with left|right
  · exact (List.nodup_append.mp nd).2.2 _ left _ List.mem_cons_self rfl
  exact (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1 right

def dropAndLink : Routine R_win 10 := .seq (win 8) protectedDrop (finishLaneRoutine false)

structure AfterLink (x : Data) (a : Anchors) (lo hi : Loc) (xs : List Point)
    (s t : Store R_win 10) (u : IncidentRec) (w f : Heap) : Prop where
  size : t.size + 4 = s.size + 4*xs.length + (retained x a).keys.card
  dis : (retained x a).Disjoint f
  hull : t.reg (win 20) = a.preHull ∧ t.reg (win 21) = a.postHull
  saved : t.reg (win 19) = s.reg (win 19)
  reload : ∀ i : Fin 124, 24 ≤ i.val → i ≠ 34 → t.reg (win i) = s.reg (win i)
  linked : ∃ y, MarkedLink x a lo hi xs y t u w (retained x a ∪ f)

theorem dropAndLink_runs {y : Store R_win 10}
    (st : CleanState D r I K u cost b p pkt h f x a lo hi v s w saved tab)
    (marked : EarlyOwners x a lo hi xs s y)
    (model : CleanSplice D r I K u cost b p xs J G false pkt h f x a lo hi t)
    (edit : PerturbedEdit I K b p xs J G false) :
    ∃ t, dropAndLink.Runs y t 73 y.size ∧
      AfterLink x a lo hi xs s t (scrubIncident v (tab a.pivot)) w (saved ∪ f) := by
  obtain ⟨_,_,_,_,_,_,_,live,_⟩ := st.history
  obtain ⟨_,_,_,_,prep,_⟩ := st.stage.history
  obtain ⟨l,r,span⟩ := prep.near.span
  have sub := remaining_span (a:=a) (pre:=l ++ [lo]) (post:=hi::r) (b:=b) live.graph (by simp [span])
  obtain ⟨_,mark⟩ := marked.packet
  obtain ⟨k,vs,e,sp,_,_,pts,path,assets,apart,ends,nil,bit⟩ := mark.result
  have orig := sp
  rw [st.heap.eq] at sp
  obtain ⟨part,dis⟩ := sp.swap st.heap.sep
  obtain ⟨z,drop,frame,safe,away,post,detail,flag⟩ :=
    protectedDrop_runs st marked part dis nil model edit
  obtain ⟨final,sep⟩ := frame.swap safe
  have rd : LinkReady x a lo hi xs z (stripped a (scrubIncident v (tab a.pivot)) w ∪ (retained x a ∪ (saved ∪ f))) :=
    ⟨k,vs,e,final,pts,path,assets,apart,post.ends orig final ends,post.nil.trans nil,flag.trans bit⟩
  have same (i : Fin 35) (a : 16 ≤ i.val) (b : i.val < 20 ∨ 24 ≤ i.val) (c : i.val < 34) :
      (mainBank z).reg i = (mainBank s).reg i :=
    (post.ports.other i a b c).trans (marked.keep (Fin.castAdd 89 i) a (by simp [Fin.ext_iff];omega))
  obtain ⟨t,go,link⟩ := linkMarked_runs rd (remnant st) sep (sub (by simp)) (sub (by simp))
    ⟨post.ports.lo.trans prep.near.lo,(same 17 (by decide) (by decide) (by decide)).trans st.nodes.2.1⟩
    ⟨post.ports.hi.trans prep.near.hi,(same 18 (by decide) (by decide) (by decide)).trans st.nodes.2.2⟩
  refine ⟨t,(Routine.seq_runs (win 8) drop go).mono le_rfl (max_le le_rfl drop.output_size),?_,away,
    ⟨(link.keep 20 (by decide)).trans post.ports.pre,(link.keep 21 (by decide)).trans post.ports.post⟩,
    (link.keep 19 (by decide)).trans (same 19 (by decide) (by decide) (by decide)),?_,z,link⟩
  · have sz : z.size + 4 = y.size + (retained x a).keys.card := by
      rw [Store.size,Store.size,part.size,frame.size,rows_union_card safe,rows_union_card away,rows_union_card dis]
      have m := stripped_size st.pivot.1
      omega
    rw [Store.size,link.keys,← marked.size];exact sz
  intro i bound ne
  rw [link.keep i (by omega)]
  induction i using Fin.addCases (m:=35) (n:=89) with
  | left i => exact same i (by simp at bound;omega) (.inr bound) (by simp [Fin.ext_iff] at ne;omega)
  | right i =>
    exact (congrFun detail i).trans (marked.keep _ (by simp;omega) ne)

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
