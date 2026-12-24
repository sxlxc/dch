module
public import DCH.Unified.Merger.SpineFront.PatchFrame
public import DCH.Unified.Merger.SpineFront.Forecast
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open Extract CutList SymbolicApply

def packAndCut := Routine.seq (main 19) makePatch Release.takeCut
def packWork (xs : List Point) := 93 + xs.length * (208 + 3 * predClock polyOrient) + 1 + 36

theorem relocateEnds {s t : InitLane.Wide} {k f g : Heap} {ls ns e}
    (sp : Split s.heap k f) (out : Split t.heap k g) (reg : t.reg = s.reg)
    (ends : Ends s k ls ns e) : Ends t k ls ns e := by
  have lift {i} {row : Row} (m : i ∈ k) (lk : s.heap.lookup i = some row) :
      t.heap.lookup i = some row := by
    rw [sp.eq,Finmap.lookup_union_left m] at lk
    exact out.read lk
  cases ends with
  | empty h => exact .empty (by rw [reg];exact h)
  | segment ready mem a b c d =>
    obtain ⟨one,two,⟨_,lk,e⟩,_,rd,h⟩ := ready
    exact .segment ⟨by rw [reg];exact one,by rw [reg];exact two,
      ⟨_,lift mem.2.2.1 lk,e⟩,_,lift mem.2.1 rd,h⟩ mem a b c d

structure PacketReady (x : Data) (a : Anchors) (lo hi : Loc) (xs : List Point)
    (k : Heap) (vs : List Loc) (t : Full) : Prop where
  size : k.keys.card = 4 * xs.length
  points : vs.map Loc.point = packet false a.pivot.side xs
  pointers : PacketFields k a.pivot.side vs
  tagged : TaggedLane.Tagged k vs (fun _ _ => none)
  assets : TaggedLane.Assets k vs
  chart : PacketChart k vs
  separate : ∀ q ∈ vs, ∀ w ∈ vs, q.node ≠ w.addr
  ends : ∃ e, Ends (mainBank (aux t)) k (vs.map Loc.addr) (vs.map Loc.node) e
  nil : (mainBank (aux t)).reg 8 = .nil
  flag : t.reg Release.alivePort = .scalar (if packetAlive x a.pivot.side a false xs then 1 else 0)
  marked : ∃ us : List Loc, vs = us.map (assigned x lo a.pivot hi)

open CutList Extract
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : Machine}
  {x : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  (post : PostSlab root I J K G u b false p xs h f (low s) owned ext x a lo hi rows l r)

include post

omit post in
theorem PostSlab.release_marked {fl : Bool}
    (slab : PostSlab root I J K G u b fl p xs h f (low s) owned ext x a lo hi rows l r)
    {v : Full} {g : Heap} (part : Split v.heap owned (g ∪ f))
    (apart : g.Disjoint f) (rootRow : g.lookup root = ext.lookup root)
    (cutRows : ∀ i ∈ cutKeys x, g.lookup i = ext.lookup i)
    (eq : v.reg (main 31) = .ptr root) {pkt : Word}
    (cand : Candidates (bank (core v)) x lo a.pivot hi pkt)
    (bit : (aux v).reg (markBank centerAliveReg) =
      .scalar (if packetAlive x b a fl xs then 1 else 0)) :
    ∃ t g', Release.takeCut.Runs v t 36 v.size ∧
      CutStep root x b (obsolete x b a lo hi fl xs) (core v) (core t) owned g g' f ∧
      t.reg Release.alivePort = .scalar (if packetAlive x b a fl xs then 1 else 0) ∧
      ∀ i, (aux t).reg (win i) = (aux v).reg (win i) := by
  let w := v.put Release.zeroPort (.scalar 0)
  have baseEq : core w = core v := by
    unfold core Store.base
    congr 1
    funext i
    exact Function.update_of_ne (ne_main _ _) ..
  have n : Release.alivePort ≠ Release.zeroPort := by
    apply scratch.injective.ne
    apply markBank.injective.ne
    intro e
    have v := congrArg Fin.val e
    simp [centerAliveReg,nilReg,markReg] at v
  have zero : w.reg Release.zeroPort = .scalar 0 := Function.update_self ..
  have flag : w.reg Release.alivePort =
      .scalar (if packetAlive x b a fl xs then 1 else 0) :=
    (Function.update_of_ne n ..).trans bit
  have hold (i : Fin 124) : (aux w).reg (win i) = (aux v).reg (win i) :=
    Function.update_of_ne (scratch.injective.ne (separate_mark _ _)) ..
  by_cases dead : packetAlive x b a fl xs = false
  · obtain ⟨z,g,run,step⟩ := slab.retireCut part apart rootRow cutRows eq cand dead
    let extra := w.extra (R:=140) (K:=R_win)
    let t : Full := z.extend extra
    have go := Release.takeCenter.bank_runs extra run
    rw [←baseEq,show (core w).extend extra = w from Store.extend_base _] at go
    have back : core t = z := Store.base_extend ..
    have yes : w.reg Release.alivePort = w.reg Release.zeroPort := by simp [flag,zero,dead]
    refine ⟨t,g,(Routine.seq_runs (main 19) (rConst_runs v 0 Release.zeroPort)
      (ifEq_true yes go)).mono le_rfl (by change max v.size (max w.size w.size) ≤ v.size; simp [w,Store.size,Store.put]),back.symm ▸ step,?_,?_⟩
    · change t.reg (Fin.natAdd 140 (markBank centerAliveReg)) = _
      simpa [t,Store.extend,extra,Store.extra,Release.alivePort] using flag
    intro i
    exact (show (aux t).reg (win i) = (aux w).reg (win i) by
      have read (v : Full) (j : Fin R_win) : (aux v).reg j = v.reg (Fin.natAdd 140 j) := rfl
      rw [read,read]
      simp [t,Store.extend,extra,Store.extra]).trans (hold i)
  have no : w.reg Release.alivePort ≠ w.reg Release.zeroPort := by
    rw [flag,zero]
    cases e : packetAlive x b a fl xs <;> simp_all
  have empty : obsolete x b a lo hi fl xs = ∅ := by
    ext c
    simp [obsolete,removal,Needed,dead]
  rw [empty]
  exact ⟨w,g,(Routine.seq_runs (main 19) (rConst_runs v 0 Release.zeroPort)
    (ifEq_false no (Routine.skip_runs w))).mono (by decide) (by change max v.size (max w.size w.size) ≤ v.size; simp [w,Store.size,Store.put]),
    baseEq.symm ▸ (show CutStep root x b ∅ (core v) (core v) owned g g f from
      ⟨part,apart,.inl ⟨rfl,rfl⟩,by simp,by simp,fun _ _ _ => rfl⟩),flag,hold⟩

theorem PostSlab.pack {v : Full} (eq : core v = s) {D : Directory} {pkt : Word}
    (edit : PerturbedEdit I K b p xs J G false)
    (cand : Candidates (bank s) x lo a.pivot hi pkt) (input : Supplied D f pkt false xs) :
    ∃ t y k vs g data, let gone := obsolete x b a lo hi false xs
      packAndCut.Runs v t (packWork xs) (s.size + 4*xs.length + 1) ∧
      CutStep root x b gone (core y) (core t) owned ext g (k ∪ f) ∧
      Split t.heap owned ((k ∪ g) ∪ f) ∧ (k ∪ g).Disjoint f ∧
      k.Disjoint ext ∧ PacketBases D vs ∧ PacketReady x a lo hi xs k vs t ∧ Forecast x data I J K G b false a lo hi xs vs ∧
      Saved (low (core t)) h root l (ids rows) r ∧ (core t).reg 1 = front (ids rows) ∧
      Candidates (bank (core t)) x lo a.pivot hi pkt ∧
      t.size + 3 * gone.card = s.size + 4*xs.length := by
  obtain ⟨y,w,one,reg,hp,mark⟩ := post.make eq cand input
  obtain ⟨k,us,e,sp,len,bases,pts,pointers,tag,assets,chart,sep,ends,nil,bit⟩ := early_link mark
  rw [hp] at sp
  obtain ⟨after,kf⟩ := post.extendPatch (t:=core y) sp reg
  have banks : bank (core y) = bank s := by funext i;exact congrFun reg (Fin.natAdd 124 i)
  have pts' : (CutList.payload (us.map (assigned x lo a.pivot hi))).map Prod.snd =
      packet false b xs := by
    simpa [CutList.payload,List.map_map,Function.comp_def,(post.plan edit).side] using pts
  have flag : (aux y).reg (markBank centerAliveReg) =
      .scalar (if packetAlive x b a false xs then 1 else 0) :=
    bit.trans (congrArg (fun v : Bool => Word.scalar (if v then 1 else 0))
      (post.packet_flag edit pts'))
  obtain ⟨t,g,go,step,alive,keep⟩ := after.release_marked after.split after.disjoint rfl (fun _ _ => rfl)
    after.saved.rootPtr (banks.symm ▸ cand) flag
  obtain ⟨saved,kept⟩ := step.saved after.saved
  obtain ⟨out,apart,inside⟩ := patchSplit step.split step.apart kf
  have ports : (mainBank (aux t)).reg = (mainBank (aux y)).reg :=
    funext fun i => keep (Fin.castAdd 89 i)
  have side := lane_side (post.input.choose_spec.choose_spec.choose_spec.1.graph)
    (anchor_lane post.near (show a.pivot ∈ [lo,a.pivot,hi] by simp))
  have points := pts
  rw [side,assigned_points] at points
  obtain ⟨data,model,_⟩ := post.forecast edit points ⟨fun _ => .nil,t.heap⟩
  have sz := mark.size
  rw [show w.size = s.size by simp only [Store.size,hp]] at sz
  refine ⟨t,y,k,_,g,data,(Routine.seq_runs (main 19) one go).mono le_rfl
    (max_le le_rfl one.output_size),step,out,apart,
    (rows_disjoint_union_right.mp (show k.Disjoint (owned ∪ (ext ∪ f)) from by
      rw [←post.split.eq]; exact sp.sep)).2 |> rows_disjoint_union_right.mp |>.1,
    bases,⟨len,pts,pointers,tag,assets,chart,sep,⟨e,?_⟩,(congrFun ports 8).trans nil,by rw [side];exact alive,us,rfl⟩,model,
    saved,?_,?_,step.size.trans sz⟩
  · exact relocateEnds sp inside ports ends
  · exact (step.keep 1 (by decide) (by decide)).trans after.head
  rw [kept,banks];exact cand

end DCH.Unified.Merger.SpineFront
