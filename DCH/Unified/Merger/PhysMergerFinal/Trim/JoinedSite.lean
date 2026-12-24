module
public import DCH.Unified.Merger.PhysMergerFinal.Trim.Replacement
import Mathlib.Tactic

/-! Physically trim and publish a closed splitter in an arbitrary frame. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Trim.Joined
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open ColumnRay TwoPhaseEngine
open FingerTree24Mut (Step)
open SplitterFast (fastSplitter Wrapped JoinedRep)
open scoped Classical

variable {s t : State} {z y : SiteData} {l r w p q : Word} {v : Loc}
  {pre post vs : List Loc} {east back cl : Bool} {f g : Heap} {x : Data} {sd : Bool}
  {ks : List ℝ} {far phi : ℕ}

theorem run_site (back : Bool) (cur : bankRegs s 0 = .ptr z.addr)
    (target : bankRegs s 6 = .ptr v.cache)
    (part : Split s.heap z.storage f) (rd : f.lookup z.addr = some (siteRow z p q l r w))
    (flags : Handoff.flags z = (.scalar (Candidate.closedCode sd),.scalar (Candidate.openCode sd)))
    {c : ProtectedColoring z.entries.length}
    (tree : Tree z.handle z.entries c z.splitterPhi z.storage)
    (eq : z.inner = pre ++ v::post) (len : z.keys.length = z.inner.length)
    (nd : (z.inner.map Loc.cache).Nodup) :
    ∃ t k y, (run sd back).Runs s t k (s.size + 2*z.inner.length + 9) ∧
      saved t = saved s ∧ Replacement s t z y f l r w ∧ y.inner = kept back pre post ∧
      (y.closed = true → ∃ n d, Guards back c n ∧
        fastSplitter.closed y.handle y.entries d y.splitterPhi y.storage ∧
        d.redEnd.val = d.beforeBlue.val ∧
        (if back then d.redEnd.val = n else d.redEnd.val + n = y.entries.length)) ∧
      k + coreOracleCost * (z.inner.length - y.inner.length) + siteReserve y ≤
        siteReserve z + overhead + 17 := by
  obtain ⟨length,sub,canon,removed,rest,key,cut,first,items⟩ := splitAt back eq len nd
  let u := s.put (port 0) z.handle
  have pos : (low u).reg 0 = z.handle := by simp [u,Fusion.reg_low,Store.put]
  have bank : saved u = saved s := by funext j;simp [u,Store.put,Fusion.reg_saved,apart]
  have start : (load.toRoutine (port 27)).Runs s u 1 s.size := by
    change s.reg (slot (laneReg 0)) = _ at cur
    exact (Step.sound _ _ (by simp [load,Step.exec,high,cur,(swapSplit part).read rd,u,siteRow])).1
  have key_ : u.reg (high 6) = (key,Word.ptr v.cache).2 :=
    (congrFun bank (laneReg 6)).trans target
  rw [←pos] at tree
  obtain ⟨a,k,phi,g,n,cl,go,save,sp,out,guard,bill⟩ :=
    code_runs (s:=u) tree part cut key_ (by simp) first
  let y := updated z (kept back pre post) (keys z back pre.length) ((low a).reg 0) phi g cl
  obtain ⟨ind,proof⟩ := Packed.ready (z:=z) out
  obtain ⟨rep,closed⟩ := proof _ _ items
  have head : bankRegs a 0 = .ptr z.addr :=
    (congrFun (save.trans bank) (laneReg 0)).trans cur
  obtain ⟨t,last,restore,heap⟩ := publish_runs head ((swapSplit sp).read rd)
    flags ind (kept back pre post) (keys z back pre.length) phi g
  have size : z.entries.length = z.inner.length := by simp [SiteData.entries,len]
  have small : y.entries.length = y.inner.length := by
    change (entries (keys z back pre.length) (kept back pre post)).length = _
    simp [entries,length,y,updated,Walk.trim]
  have keptEq : y.entries = traversal back rest := items
  have cutCount : z.inner.length = removed.length + 1 + y.inner.length := by
    rw [←size,cut,←small,keptEq]
    cases back <;> simp [traversal] <;> omega
  have sum : siteReserve y = total (traversal back rest) phi := by
    rw [←keptEq,total,small];rfl
  have base : total z.entries z.splitterPhi = siteReserve z := by rw [total,size];rfl
  have bound : u.size + 2*z.entries.length + 9 = s.size + 2*z.inner.length + 9 := by rw [size];rfl
  rw [bound] at go
  refine ⟨t,_,y,(Routine.seq_runs (port 27) start (Routine.seq_runs (port 27) go last)).mono
    le_rfl (max_le (by omega) (max_le le_rfl go.output_size)),restore.trans (save.trans bank),
    ⟨part,⟨_,_,rd⟩,⟨_,_,?_,rep⟩,?_,rfl,rfl,rfl,rfl,rfl,length,sub,canon⟩,rfl,?_,?_⟩
  · rw [heap]
    exact swapSplit ((swapSplit sp).insert
      (fun m => sp.sep _ m (Finmap.mem_of_lookup_eq_some rd)) _)
  · intro cl
    obtain ⟨d,hd,_⟩ := closed cl
    exact ⟨d,hd⟩
  · intro cl
    obtain ⟨d,hd,ok⟩ := closed cl
    exact ⟨n,d,guard cl,hd,ok⟩
  rw [base] at bill
  rw [show z.inner.length - y.inner.length = removed.length+1 by omega,sum]
  omega

end DCH.Unified.Merger.PhysMergerFinal.Start.Trim.Joined
