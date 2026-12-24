module
public import DCH.Unified.Merger.SpineFront.PassageFlip
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open Extract CutList SymbolicApply ArchivePath
def flipAndPin := Routine.seq (main 19) flipLane
  (Routine.seq (main 19) Release.takeCut
    (Routine.seq (main 19) (rCopy Release.alivePort (main 119)) (flipPatch.bank R_win)))
def flipWork := 181 + 3 * predClock polyOrient + 1 + 36 + 1 + (1 + 1 + 132)

open CutList Extract
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : Machine}
  {x : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  (post : PostSlab root I J K G u b true p xs h f (low s) owned ext x a lo hi rows l r)


include post
theorem PostSlab.flip_names (edit : PerturbedEdit I K b p xs J G true) {g : Heap}
    (keep : ∀ i ∈ laneIds x, i ∈ ext → i ∈ g) : LaneNames I J G b true p xs u u x a lo hi g := by
  obtain ⟨_,other,⟨pre,tail,span,cur⟩,lower⟩ := post.plan edit
  have mem {v : Loc} (m : v ∈ x.all) : v.addr ∈ g := by
    obtain ⟨_,rd,_⟩ := (post.cache m).1
    exact keep _ (TaggedLane.loc_key m) (Finmap.mem_of_lookup_eq_some rd)
  refine ⟨?_,fun _ => rfl,other,pre,tail,[lowerLoc a.pivot],span,lower rfl,?_,cur _ (lower rfl),?_,
    fun _ => rfl⟩
  · intro q m _
    obtain ⟨_,mv,_,addr⟩ := post.logical.names q m
    exact ⟨rfl,by rw [←addr];exact mem (inAll mv)⟩
  · intro v mv
    obtain rfl := List.mem_singleton.mp mv
    exact mem (v:=a.pivot) (inAll (b:=b) (by simp [span]))
  intro q m off
  have mq := edit.pivot.1
  cases edit
  exact (off ((List.mem_singleton.mp m).symm ▸ mq)).elim

theorem PostSlab.flip_run {v : Full} (eq : core v = s) {pkt : Word}
    (edit : PerturbedEdit I K b p xs J G true)
    (cand : Candidates (bank s) x lo a.pivot hi pkt) :
    ∃ t g data l₀ c n dst,
      flipAndPin.Runs v t flipWork s.size ∧ Split t.heap owned (g ∪ f) ∧ g.Disjoint f ∧
      g = Passage.complete dst lo a.pivot hi [single x a lo hi] ∧
      FlipCells a ext l₀ c n ∧
      DroppedCut root x b (obsolete x b a lo hi true xs) (lowered ext x a lo hi l₀ c n) dst ∧
      t.size + 3 * (obsolete x b a lo hi true xs).card = s.size ∧
      Forecast x data I J K G b true a lo hi xs [single x a lo hi] ∧
      LaneNames I J G b true p xs u u x a lo hi g ∧
      Saved (low (core t)) h root l (ids rows) r ∧ (core t).reg 1 = front (ids rows) ∧
      Candidates (bank (core t)) x lo a.pivot hi pkt ∧
      (core t).reg 119 = .scalar (if packetAlive x b a true xs then 1 else 0) := by
  obtain ⟨l₀,c,n,rd⟩ := post.flip_cells
  obtain ⟨y,one,part,sep,sz,reg,bit⟩ := post.flip_lane eq cand rd
  obtain ⟨_,_,_,live,_⟩ := post.input
  have marked : (singlePatch a).map Prod.snd = packet true b xs := by
    simpa [singlePatch] using (post.plan edit).lower rfl
  have flag := bit.trans (congrArg (fun v : Bool => Word.scalar (if v then 1 else 0))
    (post.packet_flag edit marked))
  have arg : bank (core y) = bank s := funext fun i => congrFun reg (Fin.natAdd 124 i)
  -- Releasing after demotion uses the same cut rows and root header as the slab.
  have rootRow : (lowered ext x a lo hi l₀ c n).lookup root = ext.lookup root := by
    have mem := inAll (anchor_lane post.near (show a.pivot ∈ [lo,a.pivot,hi] by simp))
    rw [lowered,flipHeap,Finmap.lookup_insert_of_ne _ (lane_away live.graph _ (TaggedLane.loc_key mem)).1.symm,
      Finmap.lookup_insert_of_ne _ (lane_away live.graph _ (TaggedLane.node_key mem)).1.symm,
      Finmap.lookup_insert_of_ne _ (lane_away live.graph _ (TaggedLane.cache_key mem)).1.symm]
  obtain ⟨w,dst,release,step,alive,_⟩ := post.release_marked part sep rootRow
    (fun _ m => post.flip_preserves rd m) ((congrFun reg 31).trans post.saved.rootPtr) (arg.symm ▸ cand) flag
  obtain ⟨frame,dis⟩ := step.split.swap step.apart
  obtain ⟨saved,kept⟩ := step.saved (post.saved.keep fun i _ => congrFun reg (Fin.castAdd 16 i))
  let ww := w.put (main 119) (w.reg Release.alivePort)
  have copy := rCopy_runs w Release.alivePort (main 119)
  have same_core (i) (ok : Release.safe i) : (core ww).reg i = (core w).reg i := by
    have off : main i ≠ main 119 := by
      intro e
      have : i.val = 119 := congrArg Fin.val e
      unfold Release.safe at ok;omega
    exact Function.update_of_ne off ..
  have cand' : Candidates (bank (core ww)) x lo a.pivot hi pkt := by
    have held : bank (core ww) = bank (core w) :=
      funext fun j => same_core (Fin.natAdd 124 j) (.inr (by simp;omega))
    rw [held,kept,arg];exact cand
  obtain ⟨z,last,out,size,keep⟩ := post.flip_patch rd edit cand' step.change frame
  let extra := ww.extra (R:=140) (K:=R_win)
  let t := z.extend extra
  have two := flipPatch.bank_runs extra last
  rw [show (core ww).extend extra = ww from Store.extend_base _] at two
  have back : core t = z := Store.base_extend ..
  have same (i : Fin 140) (m : i = 1 ∨ 4 < i.val) (ok : Release.safe i) : (core t).reg i = s.reg i := by
    rw [back]
    exact (keep i m (by unfold Release.safe at ok;unfold Passage.saved;omega)).trans ((same_core i ok).trans ((step.keep i (by omega) ok).trans (congrFun reg i)))
  have banks : bank (core t) = bank s :=
    funext fun i => same (Fin.natAdd 124 i) (.inr (by simp;omega)) (.inr (by simp;omega))
  obtain ⟨data,model,_⟩ := post.forecast edit (vs:=[lowerLoc a.pivot]) ((post.plan edit).lower rfl) ⟨fun _ => .nil,t.heap⟩
  let g := Passage.complete dst lo a.pivot hi [single x a lo hi]
  have lane (i) (key : i ∈ laneIds x) (mem : i ∈ ext) : i ∈ g := by
    rw [show g = Passage.complete dst lo a.pivot hi [single x a lo hi] from rfl,
      ←Finmap.mem_keys,Passage.complete_keys,Finmap.mem_keys]
    have nd := List.nodup_cons.mp live.graph.unique
    have off : i ∉ cutKeys x := fun m =>
      (List.nodup_append.mp (List.nodup_append.mp nd.2).1).2.2 _ key _ m rfl
    have same := step.change.same
      (fun e => nd.1 (e ▸ List.mem_append_left _ (List.mem_append_left _ key))) off
    have old : i ∈ flipHeap ext a l₀ c n (flipWord x a lo hi) := by
      rw [←Finmap.mem_keys,rd.keys,Finmap.mem_keys]
      exact mem
    obtain ⟨row,lk⟩ := Finmap.mem_iff.mp old
    exact Finmap.mem_of_lookup_eq_some (same.trans lk)
  refine ⟨t,_,data,_,_,_,dst,(Routine.seq_runs (main 19) one
    (Routine.seq_runs (main 19) release (Routine.seq_runs (main 19) copy two))).mono le_rfl
    (max_le le_rfl (max_le sz.le (max_le (release.output_size.trans sz.le) (release.output_size.trans sz.le)))),
    (out.swap dis).1,(out.swap dis).2,rfl,rd,step.change,?_,
    model,post.flip_names edit lane,?_,?_,banks.symm ▸ cand,?_⟩
  · exact (congrArg (· + 3 * (obsolete x b a lo hi true xs).card) size).trans (step.size.trans sz)
  · have stable (i : Fin 124) (lo : 4 < i.val) (hi : i.val < 104) :
        (low (core t)).reg i = (low (core w)).reg i := by
      change (core t).reg (Fin.castAdd 16 i) = (core w).reg (Fin.castAdd 16 i)
      rw [back]
      exact (keep _ (.inr lo) (.inl hi)).trans (same_core _ (.inl hi))
    refine ⟨(stable 31 (by decide) (by decide)).trans saved.rootPtr,
      (stable 7 (by decide) (by decide)).trans saved.before,
      (stable 6 (by decide) (by decide)).trans saved.after,?_⟩
    rw [←saved.data]
    apply List.map_congr_left
    intro j _
    simp only [readSlot,stable (Extract.dst j) (by simp [Extract.dst];omega) (by simp [Extract.dst];omega),
      stable (Extract.west j) (by simp [Extract.west];omega) (by simp [Extract.west];omega),
      stable (Extract.east j) (by simp [Extract.east];omega) (by simp [Extract.east];omega)]
  · exact (same 1 (.inl rfl) (by decide)).trans post.head
  rw [back]
  exact (keep 119 (by decide) (by unfold Passage.saved;decide)).trans ((show (core ww).reg 119 = w.reg Release.alivePort by rfl).trans alive)

end DCH.Unified.Merger.SpineFront
