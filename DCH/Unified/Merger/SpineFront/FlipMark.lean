module
public import DCH.Unified.Merger.SpineFront.FlipCommit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open ArchivePath SymbolicApply TaggedLane
open CutList Extract
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : Machine}
  {x : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  (post : PostSlab root I J K G u b flip p xs h f (low s) owned ext x a lo hi rows l r)

variable {l₀ c q : Row} {v : Store R_win 10}

def flipWord (x : Data) (a : Anchors) (lo hi : Loc) :=
  winnerWord x lo a.pivot hi (lowerLoc a.pivot).point

def demoteOne := Routine.seq (win 8) (rRead (win 16) 5 (win 16)) lowerMark

include post
theorem PostSlab.demoteOne_runs {pkt : Word} (cand : Candidates (bank s) x lo a.pivot hi pkt)
    (load : MarkInputs s v) (rd : FlipCells a ext l₀ c q) :
    ∃ t, demoteOne.Runs v t (170 + 3 * predClock polyOrient) s.size ∧
      Split t.heap (flipHeap ext a l₀ c q (flipWord x a lo hi)) (owned ∪ f) ∧
      t.reg (markBank centerAliveReg) =
        .scalar (if flag x a lo hi (singlePatch a) then 1 else 0) := by
  obtain ⟨_,_,_,live,_⟩ := post.input
  obtain ⟨part,dis⟩ := post.split.swap post.disjoint
  have sp : Split v.heap ext (owned ∪ f) := by rw [load.heap];exact part
  let w := v.put (win 16) (.ptr a.pivot.node)
  have start := rRead_runs v (win 16) 5 (win 16) (load.pivot.trans cand.pivotPtr) (sp.read rd.locator)
  rw [rd.search] at start
  have node : w.reg (win 16) = .ptr a.pivot.node := by simp [w,Store.put]
  obtain ⟨z,one,hp,prev,next,save,cur,patch⟩ := isolatePivot_runs (s:=w) (a:=a)
    node (sp.read rd.nodeRead) rd.x rd.y
  have read {i} {row : Row} {d} {c : Cut} (mc : c ∈ x.cuts d) (m : i ∈ c.ids)
      (lk : ext.lookup i = some row) : z.heap.lookup i = some row := by
    have nd := live.graph.unique
    simp only [Data.ids,List.nodup_cons,List.nodup_append] at nd
    have mp := inAll (anchor_lane post.near (show a.pivot ∈ [lo,a.pivot,hi] by simp))
    have ne : i ≠ a.pivot.node := fun e =>
      nd.2.1.2.2 _ (node_key mp) _ (List.mem_flatMap.mpr ⟨_,Cut.both mc,m⟩) e.symm
    rw [hp,Finmap.lookup_insert_of_ne _ ne];exact sp.read lk
  have stored (u) (m : u ∈ [lo,a.pivot,hi]) (key : Word) (port : key = optPtr u.shortcut) :
      CandStored z.heap key (choiceOf x u) := by
    have mu := anchor_lane post.near m
    rw [port,←choice_word live.graph (inAll mu)]
    unfold choiceOf
    cases e : linkedCut x u with
    | none => rfl
    | some c =>
      have mem : c ∈ x.cuts b := by
        rw [← lane_side live.graph mu];exact List.mem_of_find?_eq_some e
      obtain ⟨⟨l,r⟩,_,head,west,east⟩ := post.definitions mem
      exact ⟨rfl,_,_,_,_,_,read mem List.mem_cons_self head,west,east,rfl,rfl,
        Cut.tagged (read mem (by simp [Cut.ids]) l),Cut.tagged (read mem (by simp [Cut.ids]) r)⟩
  have hold (i : Fin 124) (ge : 35 ≤ i.val) : z.reg (win i) = v.reg (win i) :=
    (save i (by omega) (by omega)).trans (Function.update_of_ne (show win i ≠ win 16 by
      intro e;have val : i.val = 16 := congrArg Fin.val e;omega) ..)
  obtain ⟨y,two,out,bit,keep⟩ := markDistinctRoutine_runs cur patch
    (stored lo (by simp) _ ((hold 45 (by decide)).trans (load.west.trans cand.west)))
    (stored a.pivot (by simp) _ ((hold 46 (by decide)).trans (load.center.trans cand.center)))
    (stored hi (by simp) _ ((hold 47 (by decide)).trans (load.east.trans cand.east)))
  have heap : y.heap = v.heap.insert a.pivot.node
      (Function.update (isolatedRow q) 3 (flipWord x a lo hi)) := by
    apply Finmap.ext_lookup
    intro i
    by_cases e : i = a.pivot.node
    · subst i
      obtain ⟨row,old,new⟩ := out.rows _ List.mem_cons_self
      change z.heap.lookup a.pivot.node = some row at old
      rw [hp,Finmap.lookup_insert] at old
      cases Option.some.inj old
      rw [Finmap.lookup_insert];exact new
    rw [out.away _ (by simp [singlePatch,e]),hp,Finmap.lookup_insert_of_ne _ e,
      Finmap.lookup_insert_of_ne _ e];rfl
  obtain ⟨t,three,final,mark⟩ := flipCommit rd sp heap
    ((keep _).trans ((save 16 (by decide) (by decide)).trans node))
    ((keep _).trans prev) ((keep _).trans next)
  have run := Routine.seq_runs (win 8) start (Routine.seq_runs (win 8) one
    (Routine.seq_runs (win 8) two three))
  have lower : v.size = s.size := by simp only [Store.size,load.heap]
  refine ⟨t,run.mono ?_ ?_,final,(mark _).trans bit⟩
  · simp only [singlePatch,List.length_cons,List.length_nil,markStepClock];omega
  rw [←lower]
  exact max_le le_rfl (max_le start.output_size
    (max_le (one.output_size.trans start.output_size) (two.output_size.trans
      (one.output_size.trans start.output_size))))

end DCH.Unified.Merger.SpineFront
