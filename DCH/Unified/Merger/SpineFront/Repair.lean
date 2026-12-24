module
public import DCH.Unified.Merger.SpineFront.PassageWrite
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open Release Extract CutList
open CutList Extract
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : ArchivePath.State}
  {x : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  (post : PostSlab root I J K G u b false p xs h f s owned ext x a lo hi rows l r)

variable {y : Data} {vs us : List Loc} {d : Bool} {c z : Cut} {v w : Loc}
  (out : Forecast x y I J K G b false a lo hi xs vs)
variable {dst patch : Heap} {idx : IncidentRec} {m : Full} {e : Option Endpoints}
  (step : DroppedCut root x b (obsolete x b a lo hi false xs) ext dst)
  (cells : PivotCells a idx dst) (dis : patch.Disjoint dst)
  (ready : PacketReady x a lo hi xs patch vs m)
  (ends : Ends (mainBank (aux m)) patch (vs.map Loc.addr) (vs.map Loc.node) e)

include post step cells dis ready ends in
theorem PostSlab.borrowable :
    ∀ v ∈ [lo,hi], ∀ i ∈ guardTarget a.pivot v, i ∈ spliced patch a idx dst lo hi e := by
  obtain ⟨_,_,_,live,_⟩ := post.input
  intro v mv i hit
  have mv' : v ∈ [lo,a.pivot,hi] := by simp at mv ⊢;tauto
  obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (post.guard_target_live step mv' hit)
  have old := anchor_lane post.near mv'
  have mem := live.graph.shortcut v (inAll old) _ (guardTarget_eq_some.mp hit).2
  rw [lane_side live.graph old] at mem
  have key : i ∈ cutKeys x := (Cut.addr_sub _).subset (by
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mem
    exact List.mem_map_of_mem (Cut.both mq))
  exact Finmap.mem_of_lookup_eq_some
    ((post.keep_pin step cells dis ready ends key (Finmap.mem_of_lookup_eq_some rd)).trans rd)

def repairPacket := Routine.seq (main 19) selectAndSplice
  (Routine.seq (main 19) ((commitPins.toRoutine 0).bank R_win) ((Passage.commit.toRoutine 0).bank R_win))

include post out dis ready in
theorem Forecast.repair {y₀ : Full} {pkt : Word} (edit : PerturbedEdit I K b p xs J G false)
    (st : CutStep root x b (obsolete x b a lo hi false xs) (core y₀) (core m) owned ext dst (patch ∪ f))
    (cand : Candidates (bank (core m)) x lo a.pivot hi pkt) (kf : patch.Disjoint f)
    (pins : Passage.Adjusted y (repaired ext lo a.pivot hi vs) lo a.pivot hi vs) :
    ∃ t idx e, let g := Passage.complete (spliced patch a idx dst lo hi e) lo a.pivot hi vs
      repairPacket.Runs m t (54*xs.length+167) m.size ∧
      Split t.heap owned (g ∪ f) ∧ g.Disjoint f ∧ t.size + 4 = m.size ∧
      (∀ i : Fin 140, safe i → i = 1 ∨ 4 < i.val → (core t).reg i = (core m).reg i) ∧
      SurvivingCutPins y g ∧ LaneNames I J G b false p xs u (patchName I u false vs) x a lo hi g ∧
      (core t).reg 119 = m.reg Release.alivePort ∧
      PivotCells a idx dst ∧ Ends (mainBank (aux m)) patch (vs.map Loc.addr) (vs.map Loc.node) e := by
  obtain ⟨v,idx,e,go,sp,apart,sz,keep,ends,cells,west,east,L,R,flag⟩ :=
    post.selected_splice st cand ready kf
  have bankEq : bank (core v) = bank (core m) :=
    funext fun j => keep (Fin.natAdd 124 j) (.inr (by simp;omega)) (.inr (by simp;omega))
  obtain ⟨t,last,part,sep,size,reg⟩ := commit_full sp apart (bankEq.symm ▸ cand) west east
    (post.borrowable st.change cells dis ready ends)
  have done_ := out.splice_pins post st.change cells dis ready ends edit pins
  have pts := ready.points
  rw [(post.plan edit).side] at pts
  have usage := out.writable post edit pts ready.marked done_
  have at_ : (core t).reg 132 = optPtr a.pivot.shortcut := (reg 132 (by decide)).trans
    ((congrFun bankEq 8).trans cand.center)
  obtain ⟨z,writes,frame,split_,amount,kept⟩ := Passage.commit_full part sep at_
    ((reg 111 (by decide)).trans L) ((reg 112 (by decide)).trans R) usage
  refine ⟨z,idx,e,(Routine.seq_runs (main 19) go (Routine.seq_runs (main 19) last writes)).mono (by omega)
    (max_le le_rfl (max_le go.output_size (last.output_size.trans go.output_size))),frame,split_,by rw [amount,size,sz],
    fun i a b => (kept i (by omega)).trans ((reg i b).trans (keep i a (by omega))),
    done_,?_,(kept 119 (by decide)).trans ((reg 119 (by decide)).trans flag),cells,ends⟩
  have names := post.splice_names (e:=e) edit st.change cells ready
  obtain ⟨l,r,fresh,span,pts,mem,src,nm,low⟩ := names.edit
  refine ⟨?_,names.lowered,names.other,l,r,fresh,span,pts,?_,src,nm,low⟩
  · intro q mq ne
    obtain ⟨eq,m⟩ := names.survivor _ mq ne
    exact ⟨eq,by rw [←Finmap.mem_keys,Passage.complete_keys,Finmap.mem_keys];exact m⟩
  intro v mv
  rw [←Finmap.mem_keys,Passage.complete_keys,Finmap.mem_keys]
  exact mem _ mv

end DCH.Unified.Merger.SpineFront
