module

public import DCH.Parametric.PageRetirementMachine
import Mathlib.Tactic

/-! Repeatable publication of a non-overflow edit. Each constructor
records the descriptor and routing row it has just created. The next
publication consumes these receipts, including the receipt of the tip. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.PageRenewMachine
open PointerMachine BTree BTree.Addressed.DirectoryMachine Merger.Physical.BridgeCode PageEditMachine
open PageRetirementMachine (Owned receipt)
open FingerTree.ReadCode.Block (Heap)
open FingerTree.Code.Flow
open scoped Classical

private theorem erase_new {h : Heap 4} {i} (r : Words) (free : i∉h.keys) :
    (h.insert i r).erase i=h := by
  apply Finmap.ext_lookup; intro a
  by_cases e : a=i
  · subst a;rw [Finmap.lookup_erase]
    exact (Finmap.lookup_eq_none.mpr free).symm
  · simp [e]

private theorem push_owned {h k base : Heap 4} {n d w f} (history : Owned base h w n)
    (made : Pair h k d) (free : f∉k.keys) :
    Owned base (k.insert f (receipt d w)) (.ptr f) (n+1) := by
  obtain ⟨b,r,desc,fb,fd,ne,bound,rfl⟩ := made.rows
  have fe : f≠d ∧ f≠b := by
    simp [Finmap.mem_keys] at free
    exact ⟨free.1,free.2.1⟩
  have mid : d∉(h.insert b r).keys := by simp [Finmap.mem_keys,ne,show d∉h from fd]
  refine .cons (Finmap.lookup_insert _) ((Finmap.lookup_insert_of_ne _ fe.1.symm).trans (Finmap.lookup_insert _))
    bound (by simp [Finmap.mem_keys]) ⟨fe.1,fe.2,ne⟩ ?_
  rwa [erase_new _ free,erase_new _ mid,erase_new _ fb]

private theorem owned_subset {base h : Heap 4} {w n} (history : Owned base h w n) : base.keys⊆h.keys := by
  induction history with
  | nil => exact fun _ m => m
  | cons _ _ _ _ _ _ ih =>
    intro a ha;have := ih ha;simp only [Finmap.keys_erase,Finset.mem_erase] at this;exact this.2.2.2

private theorem erase_write {h : Heap 4} {a b : ℕ} (r : Words) (ne : b≠a) :
    (h.insert a r).erase b=(h.erase b).insert a r := by
  apply Finmap.ext_lookup;intro j
  by_cases ea : j=a
  · subst j;simp [ne.symm]
  · by_cases eb : j=b
    · subst j;simp [ne]
    · simp [ea,eb]

private theorem redirect_owned {base h : Heap 4} {w n} (history : Owned base h w n) {a}
    (live : a∈base.keys) (new_ : Words) : Owned (base.insert a new_) (h.insert a new_) w n := by
  induction history with
  | nil => exact .nil
  | @cons h f d r desc tail n rd dd link gr ne rest ih =>
    have survived := owned_subset rest live
    simp only [Finmap.keys_erase,Finset.mem_erase] at survived
    obtain ⟨ar,ad,af,_⟩ := survived
    refine .cons ((Finmap.lookup_insert_of_ne _ af.symm).trans rd) ((Finmap.lookup_insert_of_ne _ ad.symm).trans dd)
      link (by simp [Finmap.mem_keys,Finmap.mem_keys.mp gr]) ne ?_
    rwa [erase_write _ af.symm,erase_write _ ad.symm,erase_write _ ar.symm]

abbrev Mem := PointerMachine.Store 28 4
abbrev Code := Script 28 4
def fields : Fin 4 → Fin 16 := ![0,3,15,15]
def prepare : Code := ops [.assignment (.copy 21 3),.assignment (.clear 15)]
def stamp : Routine 28 4 := .seq 0 (prepare.code 0) (.seq 0 ((MakeRecord.make 2 fields).bank 12)
  ((assign (.copy 2 21) : Code).code 0))

private theorem stamp_runs (s : Mem) {base before : Heap 4} {d w n}
    (made : Pair before s.heap d) (history : Owned base before w n) (top : s.reg 0=.ptr d) (old : s.reg 21=w) :
    ∃ u f,stamp.Runs s u 18 (s.size+1) ∧ u.reg 21=.ptr f ∧ Owned base u.heap (.ptr f) (n+1) ∧
      Kept s.heap u.heap ∧ u.size=s.size+1 ∧ (∀ j : Fin 28,j≠2 → j≠3 → j≠15 → j≠21 → u.reg j=s.reg j) := by
  let v := (s.put 3 w).put 15 .nil
  let m := MakeRecord.made (v.base (K:=12)) 2 fields
  let f := QueryPageMachine.fresh s.heap
  let p := m.extend (v.extra (K:=12) (R:=16))
  let u := p.put 21 (.ptr f)
  have ev : prepare.exec s=some v := by simp [prepare,ops,Script.exec,Atom.exec,Assignment.eval,v,old]
  have run := (MakeRecord.make 2 fields).bank_runs (v.extra (K:=12) (R:=16))
    (MakeRecord.make_runs (v.base (K:=12)) 2 fields (by decide))
  rw [Store.extend_base] at run
  have cp : (assign (.copy 2 21) : Code).exec p=some u := rfl
  have words : (v.base (K:=12)).reg ∘ fields=receipt d w := by
    funext j;fin_cases j <;> first | rfl | exact top
  have heap : u.heap=s.heap.insert f (receipt d w) := congrArg (s.heap.insert f) words
  have count : p.size=s.size+1 := (QueryPageMachine.insert_fresh s.heap ((v.base (K:=12)).reg ∘ fields)).2
  have free : f∉s.heap.keys := fun m => Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ) m)
  refine ⟨u,f,(Routine.seq_runs 0 (prepare.sound 0 ev).1 (Routine.seq_runs 0 run
    ((assign (.copy 2 21) : Code).sound 0 cp).1)).mono (by decide)
    (by change max s.size (max (s.size+1) p.size)≤_;omega),rfl,heap ▸ push_owned history made free,
    heap ▸ (QueryPageMachine.insert_fresh ..).1,count,?_⟩
  intro j a b c e
  fin_cases j <;> first | rfl | contradiction

def mark : Code := .branch (.equal 16 17) (set 18 1) (assign (.clear 18))

private theorem mark_exec (s : Mem) (z : s.reg 17=.nil) :
    mark.exec s=some (s.put 18 (flagWord (s.reg 16))) := by
  by_cases done_ : s.reg 16=.nil <;> simp [mark,flagWord,Script.exec,Comparison.target,Merger.Physical.BridgeCode.set,
    assign,Atom.exec,Assignment.eval,z,done_]

def body : Routine 28 4 := .seq 0 ((pull.code 0).bank 8) (.seq 0 (link.bank 12) (.seq 0 stamp (mark.code 0)))
def loop : Routine 28 4 := .repeatWhile (.equal 18 17) 0 body

private theorem loop_runs {α : Type} (addr : α → ℕ) (base : Heap 4) (s : Mem)
    (p : RecordKeys.Page α) {i w fs h n} (old : Owned base s.heap h n) (history : s.reg 21=h)
    (rep : Ref addr s.heap p i) (frames : Frames addr s.heap w fs) (start : s.reg 0=.ptr i)
    (cursor : s.reg 16=w) (nil_ : s.reg 17=.nil) (ready : s.reg 18=flagWord w) :
    ∃ u j his,loop.Runs s u (150*fs.length+1) (s.size+3*fs.length) ∧ u.reg 0=.ptr j ∧
      u.reg 21=his ∧ Owned base u.heap his (n+fs.length) ∧ Ref addr u.heap (RecordKeys.Page.close fs p).ret j ∧
      Kept s.heap u.heap ∧ u.size=s.size+3*fs.length ∧ u.reg 20=s.reg 20 := by
  induction fs generalizing s p i w h n with
  | nil =>
    cases frames
    have no : (Comparison.equal 18 17).target s=some false := by simp [Comparison.target,nil_,ready,flagWord]
    exact ⟨s,i,h,(Routine.while_done (reg:=0) (body:=body) no).mono (by simp) (by simp),start,history,old,rep,
      fun _ _ lk => lk,by simp,rfl⟩
  | cons f fs ih =>
    cases frames with | @cons hd _ tail sib _ lk ok rest =>
      obtain ⟨v₁,l,r,left_,right_,pull_,vh,lp,rp,next,vnil,left,right,eq⟩ :=
        pull_run addr (s.base (K:=8)) p lk rep ok start cursor nil_
      let v := v₁.extend (s.extra (K:=8) (R:=20))
      have pullRun := (pull.code 0).bank_runs (s.extra (K:=8) (R:=20)) pull_
      rw [Store.extend_base] at pullRun
      obtain ⟨m₁,j,join_,ptr,page,kept,sz,pair⟩ := link_owned_runs addr (v.base (K:=12)) l r left right lp rp
      let m := m₁.extend (v.extra (K:=12) (R:=16))
      have joinRun := link.bank_runs (v.extra (K:=12) (R:=16)) join_
      rw [Store.extend_base] at joinRun
      have oldv : Owned base v.heap h n := vh ▸ old
      obtain ⟨z,k,stamped,his,owned,kz,cz,pass⟩ := stamp_runs m pair oldv ptr history
      have cz16 : z.reg 16=tail := (pass 16 (by decide) (by decide) (by decide) (by decide)).trans next
      have cz17 : z.reg 17=.nil := (pass 17 (by decide) (by decide) (by decide) (by decide)).trans vnil
      let y := z.put 18 (flagWord tail)
      have mark_ : mark.exec z=some y := by simpa only [cz16] using mark_exec z cz17
      have keep : Kept s.heap y.heap := fun i r hit => kz _ _ (kept i r (vh ▸ hit))
      have zs : v.size=s.size := congrArg (fun heap => heap.keys.card) vh
      have ms : m.size=v.size+2 := sz
      have ys : y.size=s.size+3 := by change z.size=s.size+3;omega
      have root : y.reg 0=.ptr j := (pass 0 (by decide) (by decide) (by decide) (by decide)).trans ptr
      obtain ⟨u,ii,ww,walk,atRoot,atHistory,final,tree,ku,su,out20⟩ :=
        ih y (f.enclose p) owned his (eq ▸ page.mono kz) (rest.mono keep) root cz16 cz17 rfl
      have go : (Comparison.equal 18 17).target s=some true := by simp [Comparison.target,nil_,ready,flagWord]
      have run := Routine.while_step go (Routine.seq_runs 0 pullRun (Routine.seq_runs 0 joinRun
        (Routine.seq_runs 0 stamped (mark.sound 0 mark_).1))) walk
      refine ⟨u,ii,ww,run.mono ?_ ?_,atRoot,atHistory,?_,tree,fun a w hit => ku a w (keep a w hit),?_,
        out20.trans (pass 20 (by decide) (by decide) (by decide) (by decide))⟩
      · change 15+1+(90+1+(18+1+2))+2+(150*fs.length+1)≤_;simp only [List.length_cons];omega
      · change max (max s.size (max s.size (max (v.size+2) (max (m.size+1) z.size)))) (max y.size (y.size+3*fs.length))≤_
        simp only [List.length_cons];omega
      · simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1] using final
      · simp only [List.length_cons];omega

def reset : Code := ops [.assignment (.clear 21),.assignment (.clear 17)]
def build : Routine 28 4 := .seq 0 (reset.code 0) (.seq 0 (tip.bank 12) (.seq 0 stamp
  (.seq 0 (mark.code 0) loop)))

private theorem build_runs {α : Type} (addr : α → ℕ) (s : Mem) (focus : RecordKeys.Page.Focus α)
    (e : RecordKeys.Item α) {lo hi w} (lk : s.heap.lookup lo=some (keyRow (QueryPageMachine.endpoint e.lo)))
    (rk : s.heap.lookup hi=some (keyRow (QueryPageMachine.endpoint e.hi)))
    (low : s.reg 2=.ptr lo) (high : s.reg 3=.ptr hi) (child : s.reg 4=.ptr (addr e.data))
    (frames : Frames addr s.heap w focus.path) (cursor : s.reg 16=w) :
    let d := focus.path.length
    let p := (RecordKeys.Page.close focus.path (.tip e)).ret
    ∃ u i h,build.Runs s u (150*d+54) (s.size+3*(d+1)) ∧ u.reg 0=.ptr i ∧ u.reg 21=h ∧
      Owned s.heap u.heap h (d+1) ∧ Ref addr u.heap p i ∧ Kept s.heap u.heap ∧
      u.size=s.size+3*(d+1) ∧ u.reg 20=s.reg 20 := by
  let t := (s.put 21 .nil).put 17 .nil
  have re : reset.exec s=some t := rfl
  obtain ⟨v,i,tip_,root,page,keep,sz,pair⟩ := tip_owned_runs addr (t.base (K:=12)) e lk rk low high child
  let b := v.extend (t.extra (K:=12) (R:=16))
  have tipRun := tip.bank_runs (t.extra (K:=12) (R:=16)) tip_
  rw [Store.extend_base] at tipRun
  obtain ⟨m,j,log_,recorded,history,keepM,mz,pass⟩ := stamp_runs b pair Owned.nil root rfl
  have m16 : m.reg 16=w := (pass 16 (by decide) (by decide) (by decide) (by decide)).trans cursor
  have m17 : m.reg 17=.nil := pass 17 (by decide) (by decide) (by decide) (by decide)
  have mr : m.reg 0=.ptr i := (pass 0 (by decide) (by decide) (by decide) (by decide)).trans root
  let y := m.put 18 (flagWord w)
  have ev : mark.exec m=some y := by simpa only [m16] using mark_exec m m17
  have keepY : Kept s.heap y.heap := fun i r hit => keepM _ _ (keep i r hit)
  obtain ⟨u,k,h,walk,ans,last_,final,ref,ku,su,dest⟩ := loop_runs addr s.heap y (.tip e)
    history recorded (page.mono keepM) (frames.mono keepY) mr m16 m17 rfl
  have trace := Routine.seq_runs 0 (reset.sound 0 re).1 (Routine.seq_runs 0 tipRun (Routine.seq_runs 0 log_
    (Routine.seq_runs 0 (mark.sound 0 ev).1 walk)))
  have bs : b.size=s.size+2 := sz
  have ys : y.size=s.size+3 := by change m.size=s.size+3;omega
  refine ⟨u,k,h,trace.mono ?_ ?_,ans,last_,?_,ref,fun i r hit => ku i r (keepY i r hit),by omega,
    dest.trans (pass 20 (by decide) (by decide) (by decide) (by decide))⟩
  · change 4+1+(23+1+(18+1+(2+1+(150*focus.path.length+1))))≤_;omega
  · change max s.size (max (s.size+2) (max (b.size+1) (max m.size (y.size+3*focus.path.length))))≤_;omega
  · simpa only [Nat.zero_add,Nat.add_comm 1] using final

def publish : Code := ops [.read 0 2 1,.write 20 0 1,.assignment (.copy 20 0)]
def install : Routine 28 4 := .seq 0 build (publish.code 0)
def renew : Routine 28 4 := .seq 0 PageRetirementMachine.collect install

/-- First publication from a stable header and its protected sibling
subtrees. It constructs one receipt for each new descriptor/route pair. -/
theorem install_runs {α : Type} (addr : α → ℕ) (core : Heap 4) (s : Mem) (g : ℕ)
    (st : RecordKeys.Store α) (focus : RecordKeys.Page.Focus α) (e : RecordKeys.Item α)
    {a hdr w lo hi} (separate : a∉core.keys) (fields : PagePublicationMachine.Header hdr)
    (start : s.heap=core.insert a hdr)
    (dest : s.reg 20=.ptr a) (lk : core.lookup lo=some (keyRow (QueryPageMachine.endpoint e.lo)))
    (rk : core.lookup hi=some (keyRow (QueryPageMachine.endpoint e.hi)))
    (low : s.reg 2=.ptr lo) (high : s.reg 3=.ptr hi) (child : s.reg 4=.ptr (addr e.data))
    (frames : Frames addr core w focus.path) (cursor : s.reg 16=w) :
    ∃ u p root receipts,install.Runs s u (150*focus.path.length+61) (s.size+3*(focus.path.length+1)) ∧
      u.size=s.size+3*(focus.path.length+1) ∧
      (st.repair g focus (.one e)).ret=.one ⟨st.arity,p⟩ ∧ u.reg 0=.ptr a ∧ u.reg 21=receipts ∧
      Owned (core.insert a (Function.update hdr 0 (.ptr root))) u.heap receipts (focus.path.length+1) ∧
      PagePublicationMachine.Header (Function.update hdr 0 (.ptr root)) ∧
      u.heap.lookup a=some (Function.update hdr 0 (.ptr root)) ∧
      PagePublicationMachine.Published addr (core.insert a hdr) u.heap a hdr p := by
  let base := core.insert a hdr
  let p := (RecordKeys.Page.close focus.path (.tip e)).ret
  have coreKeep : Kept core base := by
    intro i r lk
    have ne : i≠a := fun eq => separate (eq ▸ Finmap.mem_of_lookup_eq_some lk)
    exact (Finmap.lookup_insert_of_ne _ ne).trans lk
  have inT : Kept core s.heap := start ▸ coreKeep
  obtain ⟨v,d,his,built,ptr,hp,owned,ref,keep,vs,destination⟩ := build_runs addr s focus e
    (inT _ _ lk) (inT _ _ rk) low high child (frames.mono inT) cursor
  obtain ⟨lo',hi',root,dk,_,_,dir⟩ := ref.read
  have vd : v.reg 20=.ptr a := destination.trans dest
  have orig : base.lookup a=some hdr := Finmap.lookup_insert _
  have header : v.heap.lookup a=some hdr := keep _ _ (start ▸ orig)
  let replacement := Function.update hdr 0 (.ptr root)
  let out := PagePublicationMachine.redirected v.heap a hdr root
  let u : Mem := ⟨Function.update (Function.update v.reg 1 (.ptr root)) 0 (.ptr a),out⟩
  have ev : publish.exec v=some u := by
    simp [publish,ops,Script.exec,Atom.exec,Assignment.eval,ptr,vd,dk,descRow,row,Store.put,Function.update,header,
      u,out,PagePublicationMachine.redirected]
  obtain ⟨write_,us⟩ := publish.sound 0 ev
  have owned' := redirect_owned (by simpa only [start,base] using owned : Owned base v.heap his (focus.path.length+1))
    (Finmap.mem_of_lookup_eq_some orig) replacement
  have source : (base.insert a replacement)=core.insert a replacement := Finmap.insert_insert _
  have run := Routine.seq_runs 0 built write_
  refine ⟨u,p,root,his,run.mono ?_ ?_,by omega,rfl,rfl,hp,source ▸ owned',⟨?_,fields.vertical⟩,Finmap.lookup_insert _,
    ⟨⟨root,Finmap.lookup_insert _,PagePublicationMachine.dir_keep header fields root dir⟩,?_,?_,?_⟩⟩
  · change 150*focus.path.length+54+1+6≤_;omega
  · omega
  · intro x;change Word.ptr root ≠ Word.scalar x;simp
  · intro j ne r hit;exact (Finmap.lookup_insert_of_ne _ ne).trans (keep _ _ (start ▸ hit))
  · intro j S old_;exact PagePublicationMachine.vertical_keep header fields root ((by simpa only [start] using old_ : Incremental.VerticalMachine.At s.heap j S).mono keep)
  · intro j T old_;exact PagePublicationMachine.contact_keep header fields root ((by simpa only [start] using old_ : Incremental.ContactMachine.AtTree s.heap j T).mono keep)

/-- A single-child replacement retires its old path, publishes the
replacement at the same resident address, and returns the receipts for
the next transaction on this focus. Both initial and final occupancy and
the peak coincide, independently of the number of previous publications. -/
theorem renew_runs {α : Type} (addr : α → ℕ) (core : Heap 4) (s : Mem) (g : ℕ)
    (st : RecordKeys.Store α) (focus : RecordKeys.Page.Focus α) (e : RecordKeys.Item α)
    {a hdr old w lo hi} (separate : a∉core.keys) (fields : PagePublicationMachine.Header hdr)
    (oldPath : Owned (core.insert a hdr) s.heap old (focus.path.length+1)) (head : s.reg 21=old)
    (dest : s.reg 20=.ptr a) (lk : core.lookup lo=some (keyRow (QueryPageMachine.endpoint e.lo)))
    (rk : core.lookup hi=some (keyRow (QueryPageMachine.endpoint e.hi)))
    (low : s.reg 2=.ptr lo) (high : s.reg 3=.ptr hi) (child : s.reg 4=.ptr (addr e.data))
    (frames : Frames addr core w focus.path) (cursor : s.reg 16=w) :
    ∃ u p root receipts,renew.Runs s u (169*focus.path.length+90) s.size ∧ u.size=s.size ∧
      (st.repair g focus (.one e)).ret=.one ⟨st.arity,p⟩ ∧ u.reg 0=.ptr a ∧ u.reg 21=receipts ∧
      Owned (core.insert a (Function.update hdr 0 (.ptr root))) u.heap receipts (focus.path.length+1) ∧
      PagePublicationMachine.Header (Function.update hdr 0 (.ptr root)) ∧
      u.heap.lookup a=some (Function.update hdr 0 (.ptr root)) ∧
      PagePublicationMachine.Published addr (core.insert a hdr) u.heap a hdr p := by
  let base := core.insert a hdr
  obtain ⟨t,free_,start,regs⟩ := PageRetirementMachine.collect_runs base s oldPath head
  have pr (j : Fin 21) : (t.base (K:=7)).reg j=(s.base (K:=7)).reg j := congrFun regs j
  obtain ⟨u,p,i,h,write_,size,published⟩ := install_runs addr core t g st focus e separate fields start
    ((pr 20).trans dest) lk rk ((pr 2).trans low) ((pr 3).trans high) ((pr 4).trans child) frames ((pr 16).trans cursor)
  have before : t.size=base.keys.card := congrArg (fun h => h.keys.card) start
  have count : s.size=base.keys.card+3*(focus.path.length+1) := oldPath.card
  exact ⟨u,p,i,h,(Routine.seq_runs 0 free_ write_).mono (by omega) (by omega),by omega,published⟩

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.PageRenewMachine
