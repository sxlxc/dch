module
public import DCH.Unified.Merger.SpineFront.FlipSelect
public import DCH.Unified.Merger.SpineFront.PassageSingle
public import DCH.Unified.Merger.SpineFront.CutFields
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open FingerTree24Mut (Step)
open Extract CutList


def flipPatch := Routine.seq 19 Passage.singleScan
  (.seq 19 flipSelect (Passage.commit.toRoutine 0))

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : Machine}
  {x : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  (post : PostSlab root I J K G u b true p xs h f (low s) owned ext x a lo hi rows l r)

variable {l₀ c n : Row} (rd : FlipCells a ext l₀ c n) {v : Machine} {pkt : Word}

include post rd

theorem PostSlab.flip_live (edit : PerturbedEdit I K b p xs J G true) {g : Heap}
    (drop : DroppedCut root x b (obsolete x b a lo hi true xs) (lowered ext x a lo hi l₀ c n) g) :
    Passage.Live (repaired g lo a.pivot hi [single x a lo hi]) lo a.pivot hi [single x a lo hi] := by
  obtain ⟨_,_,_,live,_⟩ := post.input
  obtain ⟨data,model,_⟩ := post.forecast edit (vs:=[lowerLoc a.pivot]) ((post.plan edit).lower rfl)
    ⟨fun _ => .nil,g⟩
  have targets := model.targets post edit ((post.plan edit).lower rfl) ⟨[lowerLoc a.pivot],rfl⟩
  intro d i hit
  obtain ⟨owner,exists_⟩ := Passage.target_some.mp hit
  obtain ⟨q,vir⟩ := Option.ne_none_iff_exists'.mp exists_
  obtain ⟨u,v,pair,turn,_⟩ := Passage.picked_hit vir
  obtain ⟨w,mw,yes⟩ : ∃ w ∈ [lo,single x a lo hi,hi], w.shortcut = some i := by
    cases d
    · exact ⟨v,pair.mem.2,(show v.shortcut = a.pivot.shortcut from turn.2).trans owner⟩
    exact ⟨u,pair.mem.1,(show u.shortcut = a.pivot.shortcut from turn.1).trans owner⟩

  obtain ⟨_,_,_,span⟩ := model.span
  have m : w ∈ data.lane b := by
    rw [span];change w ∈ (_ ++ [lo]) ++ [single x a lo hi] ++ hi :: _
    simp at mw ⊢;tauto
  obtain ⟨q',mq,rfl⟩ := targets b w m i yes
  obtain ⟨z,keep,key,_⟩ := model.cuts b q' mq
  rw [key,repaired,←Finmap.mem_keys,retarget_keys,Finmap.mem_keys]
  have mc := (retained_mem.mp keep).1
  obtain ⟨_,_,_,_,lk,w,e⟩ := post.exterior.cuts _ _ mc
  obtain ⟨⟨l,r⟩,row,head,l0,r1⟩ := post.definitions mc
  cases Option.some.inj (lk.symm.trans head)
  have lift {j q} (mj : j ∈ z.ids) (hq : ext.lookup j = some q) :
      (lowered ext x a lo hi l₀ c n).lookup j = some q := by
    exact (post.flip_preserves rd (List.mem_flatMap.mpr ⟨_,Cut.both mc,mj⟩)).trans hq
  obtain ⟨_,_,out,_⟩ := drop.pins live.graph keep
    ⟨⟨lift (by simp [Cut.ids]) l,lift (by simp [Cut.ids]) r⟩,_,
      lift List.mem_cons_self head,l0,r1,w,e⟩
  exact Finmap.mem_of_lookup_eq_some out

theorem PostSlab.flip_patch (edit : PerturbedEdit I K b p xs J G true)
    (cand : Candidates (bank v) x lo a.pivot hi pkt) {g : Heap}
    (drop : DroppedCut root x b (obsolete x b a lo hi true xs) (lowered ext x a lo hi l₀ c n) g)
    (sp : Split v.heap g (owned ∪ f)) :
    ∃ t, flipPatch.Runs v t 132 v.size ∧
      Split t.heap (Passage.complete g lo a.pivot hi [single x a lo hi])
        (owned ∪ f) ∧ t.size = v.size ∧
      ∀ i : Fin 140, i = 1 ∨ 4 < i.val → Passage.saved i → t.reg i = v.reg i := by
  let fresh := single x a lo hi
  obtain ⟨_,left,lc⟩ := post.flip_neighbor rd (z:=lo) (by simp)
  obtain ⟨_,right,rc⟩ := post.flip_neighbor rd (z:=hi) (by simp)
  obtain ⟨_,loc,key,tag⟩ := flip_access (x:=x) (lo:=lo) (hi:=hi) rd
  obtain ⟨_,_,_,live,_⟩ := post.input
  have preserve {v : Loc} (m : v ∈ [lo,a.pivot,hi]) :
      g.lookup v.addr = (lowered ext x a lo hi l₀ c n).lookup v.addr := by
    have key := TaggedLane.loc_key (inAll (anchor_lane post.near m))
    have nd := List.nodup_cons.mp live.graph.unique
    exact drop.same (fun e => nd.1 (e ▸ List.mem_append_left _ (List.mem_append_left _ key)))
      (fun hit => (List.nodup_append.mp (List.nodup_append.mp nd.2).1).2.2 _ key _ hit rfl)
  have left := (preserve (v:=lo) (by simp)).trans left
  have right := (preserve (v:=hi) (by simp)).trans right
  have loc := (preserve (v:=a.pivot) (by simp)).trans loc
  change _ = optPtr fresh.shortcut at tag

  obtain ⟨y,one,hp,keep,L,R⟩ := Passage.single_scan (v:=fresh) cand cand.pivotPtr
    (sp.read loc) tag key (sp.read left) lc (sp.read right) rc
  have eq : bank y = bank v :=
    funext fun i => keep.safe (Fin.natAdd 124 i) (.inr (by simp;omega))
  obtain ⟨t,two,part,sz,reg⟩ := post.flip_select rd (v:=y) (eq.symm ▸ cand) drop
    (by rw [hp];exact sp)
  have addr : t.reg 132 = optPtr a.pivot.shortcut := (reg 132 (by decide)).trans
    ((keep 132 (by unfold Passage.saved;decide)).trans cand.center)
  obtain ⟨z,three,out,amt,save⟩ := Passage.commit_exec part addr
    ((reg 111 (by decide)).trans L) ((reg 112 (by decide)).trans R)
    (post.flip_live rd edit drop)
  have size : y.size = v.size := by rw [Store.size,Store.size,hp]
  exact ⟨z,(Routine.seq_runs 19 one (Routine.seq_runs 19 two three)).mono (by omega)
    (max_le le_rfl (max_le one.output_size (two.output_size.trans one.output_size))),
    out,amt.trans (sz.trans size),fun i m h => (save i (by omega)).trans
      ((reg i m).trans (keep i h))⟩

end DCH.Unified.Merger.SpineFront
