module
public import DCH.Unified.Merger.PhysMergerFinal.Trim.Extreme
import Mathlib.Tactic

/-! Read both mode flags from the physical header. No choice of branch
is supplied by the caller. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Trim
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
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)

def mode (sd : Bool) : Step R_tp 10 :=
  .seq (.read (high 0) 6 (port 1)) (.const (Candidate.closedCode sd) (port 2))

def cut (sd back : Bool) : Machine :=
  .seq (port 27) ((mode sd).toRoutine (port 27))
    (ifEq (port 1) (port 2) (Joined.run sd back) (program back))

def any (sd east : Bool) : Machine :=
  .seq (port 27) ((inspect east).toRoutine (port 27))
    (ifEq (high 7) (port 1) (.skip _ _) (cut sd (!east)))

def Colors (z y : SiteData) (back : Bool) :=
  y.closed = true → z.closed = true ∧ (y = z ∨ ∃ c n d,
    Joined.Tree z.handle z.entries c z.splitterPhi z.storage ∧
    Extreme z back c ∧ Joined.Guards back c n ∧
    (if back then y.inner <+: z.inner else y.inner <:+ z.inner) ∧
    fastSplitter.closed y.handle y.entries d y.splitterPhi y.storage ∧
    d.redEnd.val = d.beforeBlue.val ∧
    (if back then d.redEnd.val = n else d.redEnd.val + n = y.entries.length))

theorem mode_runs (cur : bankRegs s 0 = .ptr z.addr)
    (rd : s.heap.lookup z.addr = some (siteRow z p q l r w))
    (flags : Handoff.flags z = (.scalar (Candidate.closedCode sd),.scalar (Candidate.openCode sd))) :
    ∃ u, ((mode sd).toRoutine (port 27)).Runs s u 3 s.size ∧ u.heap = s.heap ∧
      saved u = saved s ∧ (u.reg (port 1) = u.reg (port 2) ↔ z.closed = true) := by
  let u := (s.put (port 1) z.flags).put (port 2) (.scalar (Candidate.closedCode sd))
  change s.reg (slot (laneReg 0)) = _ at cur
  refine ⟨u,(Step.sound _ _ ?_).1,rfl,?_,?_⟩
  · simp [mode,Step.exec,Store.put,u,high,cur,rd,siteRow]
  · funext i
    simp [u,Store.put,Fusion.reg_saved,apart]
  simp (disch := apply Fusion.ports;decide) [u,Store.put]
  cases e : z.closed
  · have value : z.flags = .scalar (Candidate.openCode sd) := by
      rw [SiteData.flags,e]
      exact congrArg Prod.snd flags
    rw [value]
    cases sd <;> norm_num [Candidate.openCode,Candidate.closedCode,Bool.toNat]
  exact iff_of_true (by rw [SiteData.flags,e];exact congrArg Prod.fst flags) rfl

theorem Replacement.preceded {u : State} (res : Replacement u t z y f l r w)
    (eq : u.heap = s.heap) : Replacement s t z y f l r w :=
  {res with before := eq ▸ res.before}

theorem cut_runs (back : Bool) (cur : bankRegs s 0 = .ptr z.addr)
    (target : bankRegs s 6 = .ptr v.cache)
    (part : Split s.heap z.storage f) (rd : f.lookup z.addr = some (siteRow z p q l r w))
    (flags : Handoff.flags z = (.scalar (Candidate.closedCode sd),.scalar (Candidate.openCode sd)))
    (rep : Opening.Represents z p q)
    (eq : z.inner = pre ++ v::post) (len : z.keys.length = z.inner.length)
    (nd : (z.inner.map Loc.cache).Nodup) :
    ∃ t k y, (cut sd back).Runs s t k (s.size + 2*z.inner.length + 9) ∧
      Keep s t ∧ Replacement s t z y f l r w ∧ y.inner = kept back pre post ∧ Colors z y back ∧
      k + coreOracleCost * (z.inner.length - y.inner.length) + siteReserve y ≤
        siteReserve z + Joined.overhead + 22 := by
  obtain ⟨u,init,hp,save,test⟩ := mode_runs cur ((swapSplit part).read rd) flags
  have one : bankRegs u 0 = .ptr z.addr := (congrFun save (laneReg 0)).trans cur
  have two : bankRegs u 6 = .ptr v.cache := (congrFun save (laneReg 6)).trans target
  have size := init.output_size
  by_cases closed : z.closed = true
  · rw [Opening.Represents,ite_eq_left closed] at rep
    obtain ⟨c,tree,outer⟩ := extreme back rep
    obtain ⟨t,k,y,run,safe,out,kept_,colors,bill⟩ :=
      Joined.run_site back one two (hp.symm ▸ part) rd flags tree eq len nd
    refine ⟨t,_,y,(Routine.seq_runs (port 27) init
      (ifEq_true (Q:=program back) (test.mpr closed) run)).mono le_rfl (by omega),
      fun j _ _ => congrFun (safe.trans save) j,out.preceded hp,kept_,?_,by omega⟩
    intro cl
    obtain ⟨n,d,guard,ok⟩ := colors cl
    refine ⟨closed,.inr ⟨c,n,d,tree,outer,guard,?_,ok⟩⟩
    rw [kept_,eq]
    cases back
    · exact ⟨pre ++ [v],by simp [kept]⟩
    exact ⟨v::post,rfl⟩
  obtain ⟨t,k,y,run,_,out,bill⟩ := program_runs back one two (hp.symm ▸ part)
    rd (Bool.eq_false_iff.mpr closed) rep eq len nd
  have res := out.preceded save
  obtain ⟨p',q',m,tree,phi,sp⟩ := res.tree
  refine ⟨t,_,y,(Routine.seq_runs (port 27) init
    (ifEq_false (P:=Joined.run sd back) (mt test.mp closed) run)).mono le_rfl (by omega),
    res.keptBank,⟨part,⟨_,_,rd⟩,⟨_,_,sp,?_⟩,by simp [res.opened],res.unchanged.1,
      res.unchanged.2.1,res.unchanged.2.2.1,by rw [res.shape];rfl,res.unchanged.2.2.2.1,
      res.length,res.sublist,res.canonical⟩,by rw [res.shape];rfl,?_,by omega⟩
  · rw [Opening.Represents,ite_eq_right (by simp [res.opened])]
    exact ⟨m,tree,phi⟩
  simp [Colors,res.opened]

theorem any_runs {xs ys : List SiteData} (cur : bankRegs s 0 = .ptr z.addr)
    (choose : Choice z east s vs)
    (part : Split s.heap z.storage f) (rd : f.lookup z.addr = some (siteRow z p q l r w))
    (src : StampedPayload x sd s.heap z l r) (rep : Opening.Represents z p q)
    (nd : (z.inner.map Loc.cache).Nodup) (work : Worklist s.heap (xs ++ z::ys)) :
    ∃ t k y, (any sd east).Runs s t k (s.size + 2*z.inner.length + 9) ∧
      Keep s t ∧ Replacement s t z y f l r w ∧ y.inner = vs ∧ Colors z y (!east) ∧
      k + coreOracleCost * (z.inner.length - y.inner.length) + siteReserve y ≤
        siteReserve z + Joined.overhead + 29 := by
  obtain ⟨u,go,heap,safe,ptr,tag⟩ := inspect_runs east cur work
  have bank (i) : bankRegs u i = bankRegs s i := congrFun safe _
  have dec : u.reg (high 7) = u.reg (port 1) ↔
      bankRegs s 7 = .ptr (bound z east).vertex.cache := by
    change bankRegs u 7 = _ ↔ _
    rw [tag,bank]
  have size := go.output_size
  rcases choose with ⟨eq,rfl⟩|⟨ne,pre,v,post,cut_,near,rfl⟩
  · have orig : f.insert z.addr (siteRow z p q l r w) = f := by
      apply Finmap.ext_lookup
      intro i
      by_cases e : i = z.addr
      · rw [e,Finmap.lookup_insert,rd]
      exact Finmap.lookup_insert_of_ne _ e
    exact ⟨u,_,z,(Routine.seq_runs (port 27) go
      (ifEq_true (Q:=cut sd (!east)) (dec.mpr eq) (Routine.skip_runs u))).mono le_rfl (by omega),
      fun j _ _ => congrFun safe j,
      ⟨part,⟨_,_,rd⟩,⟨p,q,by rw [heap,orig];exact part,rep⟩,src.closed,rfl,rfl,rfl,rfl,rfl,
        src.length,List.Sublist.refl _,id⟩,rfl,fun h => ⟨h,.inl rfl⟩,by simp;omega⟩
  obtain ⟨t,k,y,run,keep,res,shape,colors,bill⟩ := cut_runs (!east) ((bank 0).trans cur)
    ((bank 6).trans near) (heap.symm ▸ part) rd src.flags rep cut_ src.length nd
  refine ⟨t,_,y,(Routine.seq_runs (port 27) go
    (ifEq_false (P:=.skip _ _) (mt dec.mp ne) run)).mono le_rfl (by omega),
    fun j l r => (keep j l r).trans (congrFun safe j),res.preceded heap,shape,colors,by omega⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Trim
