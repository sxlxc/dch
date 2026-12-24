module
public import DCH.Unified.Merger.SpineFront.PassageBank
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open Release Extract CutList SymbolicApply

def selectAndSplice := Routine.seq (main 19) Passage.pair
  (Routine.seq (main 19) (rCopy Release.alivePort (main 119)) splicePacket)

open CutList Extract
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : ArchivePath.State}
  {x : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  (post : PostSlab root I J K G u b false p xs h f s owned ext x a lo hi rows l r)

variable {dst patch : Heap} {gone : Finset Cut} {m y : Full} {vs : List Loc} {pkt : Word}

include post
theorem PostSlab.selected_splice (step : CutStep root x b gone (core y) (core m) owned ext dst (patch ∪ f))
    (cand : Candidates (bank (core m)) x lo a.pivot hi pkt)
    (ready : PacketReady x a lo hi xs patch vs m) (kf : patch.Disjoint f) :
    ∃ t idx e, selectAndSplice.Runs m t (54*xs.length+115) m.size ∧
      Split t.heap owned (spliced patch a idx dst lo hi e ∪ f) ∧
      (spliced patch a idx dst lo hi e).Disjoint f ∧
      t.size + 4 = m.size ∧ (∀ i : Fin 140, safe i → i.val < 2 ∨ 4 < i.val →
        (core t).reg i = (core m).reg i) ∧
      Ends (mainBank (aux m)) patch (vs.map Loc.addr) (vs.map Loc.node) e ∧
      PivotCells a idx dst ∧ (core t).reg 106 = .ptr (westGuard lo hi vs).cache ∧
      (core t).reg 107 = .ptr (eastGuard lo hi vs).cache ∧
      (core t).reg 111 = Passage.value (Passage.picked lo a.pivot hi vs false) ∧
      (core t).reg 112 = Passage.value (Passage.picked lo a.pivot hi vs true) ∧
      (core t).reg 119 = m.reg Release.alivePort := by
  obtain ⟨_,_,_,live,ov⟩ := post.input
  obtain ⟨_,l,lc,_⟩ := post.fields live ov step.change
    (anchor_lane post.near (show lo ∈ [lo,a.pivot,hi] by simp))
  obtain ⟨_,r,rc,_⟩ := post.fields live ov step.change
    (anchor_lane post.near (show hi ∈ [lo,a.pivot,hi] by simp))
  obtain ⟨v,one,hp,save,west,east,L,R,ports⟩ := Passage.pair_runs step kf ready cand l lc r rc
  let u := v.put (main 119) (v.reg Release.alivePort)
  have go := rCopy_runs v Release.alivePort (main 119)
  have same_aux : aux u = aux m := by
    rw [←ports]
    apply (Store.mk.injEq ..).mpr
    exact ⟨funext fun i => Function.update_of_ne (ne_main 119 i).symm ..,rfl⟩
  have stay (i) (ok : safe i) : (core u).reg i = (core m).reg i := by
    have off : main i ≠ main 119 := by
      intro e
      have : i.val = 119 := congrArg Fin.val e
      unfold safe at ok;omega
    exact (Function.update_of_ne off ..).trans (save i ok)
  have back : bank (core u) = bank (core m) :=
    funext fun j => stay (Fin.natAdd 124 j) (.inr (by simp;omega))
  have same : (core u).heap = (core m).heap := hp
  have sz : u.size = m.size := by simp only [u,Store.size,Store.put,hp]
  have next : CutStep root x b gone (core y) (core u) owned ext dst (patch ∪ f) := by
    refine {step with
      split := by rw [same];exact step.split
      keys := by rw [same];exact step.keys
      size := by rw [show (core u).size = (core m).size from sz];exact step.size
      keep := fun i n h => (stay i h).trans (step.keep i n h)}
  have loaded : PacketReady x a lo hi xs patch vs u := by
    refine {ready with ends := by rw [same_aux];exact ready.ends
                       nil := by rw [same_aux];exact ready.nil
                       flag := by
                         change (aux u).reg (markBank centerAliveReg) = _
                         rw [same_aux];exact ready.flag}
  obtain ⟨t,idx,e,two,out,apart,size,reg,ends,cells⟩ :=
    post.splice next (back.symm ▸ cand) loaded kf
  rw [same_aux] at ends
  refine ⟨_,_,_,(Routine.seq_runs (main 19) one (Routine.seq_runs (main 19) go two)).mono (by omega)
      (max_le le_rfl (max_le one.output_size sz.le)),
    out,apart,size.trans sz,fun i h n => (reg i n).trans (stay i h),ends,cells,
    (reg 106 (by decide)).trans ((show (core u).reg 106 = (core v).reg 106 from rfl).trans west),
    (reg 107 (by decide)).trans ((show (core u).reg 107 = (core v).reg 107 from rfl).trans east),
    (reg 111 (by decide)).trans ((show (core u).reg 111 = (core v).reg 111 from rfl).trans L),
    (reg 112 (by decide)).trans ((show (core u).reg 112 = (core v).reg 112 from rfl).trans R),
    (reg 119 (by decide)).trans ?_⟩
  change u.reg (main 119) = _
  rw [show u.reg (main 119) = v.reg Release.alivePort by simp [u,Store.put]]
  exact congrArg (fun z : Store R_win 10 => z.reg (markBank centerAliveReg)) ports

end DCH.Unified.Merger.SpineFront
