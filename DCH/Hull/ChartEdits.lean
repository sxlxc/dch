module

public import DCH.Hull.ChartStore
import Mathlib.Tactic

/-! Run a legal hull edit once in each rotated or reflected coordinate system.
Two private registers protect the original argument across arbitrary chart calls.
The invariant may describe different sets during a partially completed edit. -/

@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartEdits
open PointerMachine

abbrev Key := Frame × Bool
abbrev Family := Key → Finset Point
abbrev FamilyRep (K F : ℕ) := Family → ℕ → Store K F → Prop

def charts (S : Finset Point) : Family := fun k => chartSet S k.1 k.2

def order : List Key := Frame.all.flatMap (fun k => [(k,false),(k,true)])

private theorem full (k : Key) : k ∈ order := by
  obtain ⟨k,r⟩ := k
  cases k <;> cases r <;> decide

private theorem distinct : order.Nodup := by decide

structure Operations (K F : ℕ) extends Kernel K F where
  modify : Key → Bool → Routine (9+K) F

/-- A call updates one specified copy. The space allowance includes all
resident charts, even when they have different sizes. -/
structure Spec (P : Operations K F) (I : FamilyRep K F) (C : ℕ) : Prop where
  initial : ∃ cr, I (charts ∅) cr ⟨fun _ => .nil,∅⟩
  size : ∀ B cr m n, I B cr m → (∀ k, (B k).card ≤ n) → m.size ≤ C*(1+n)
  vertical : ∀ S cr, VerticalSpec P.toKernel (I (charts S) cr) S (C*logBudget S.card) (C*(1+S.card))
  contact : ∀ S cr, ContactSpec P.toKernel (I (charts S) cr) S (C*logBudget S.card) (C*(1+S.card))
  modify : ∀ k er B cr (s : Memory K F) p n, I B cr (saved s) →
    (∀ j, (B j).card ≤ n) → (editOp er p).legal (B k) → Argument s p →
    ∃ t credit cost, (P.modify k er).Runs s t cost (C*(1+n)) ∧
      I (Function.update B k ((editOp er p).apply (B k))) credit (saved t) ∧
      cost+credit ≤ cr+C*logBudget (B k).card

abbrev Bank (K : ℕ) := (9+K)+2
def argReg (K : ℕ) (i : Fin 9) : Fin (Bank K) := Fin.castAdd 2 (port i)
def temp (K : ℕ) (i : Fin 2) : Fin (Bank K) := Fin.natAdd (9+K) i

private theorem apart (i : Fin 9) (j : Fin 2) : argReg K i ≠ temp K j := by
  intro h
  have := congrArg Fin.val h
  simp [argReg,temp,port] at this
  omega

def movePair (K F : ℕ) (keep : Bool) : Routine (Bank K) F :=
  let a := argReg K 1
  let b := argReg K 2
  let x := temp K 0
  let y := temp K 1
  Assignment.sequence (argReg K 0) F
    (if keep then [.copy a x,.copy b y] else [.copy x a,.copy y b])

private theorem backup {s : Store (Bank K) F} {p : Point} (arg : Argument s.base p) :
    ∃ t, (movePair K F true).Runs s t 4 s.size ∧ t.base=s.base ∧
      t.extra 0=.scalar p.1 ∧ t.extra 1=.scalar p.2 := by
  let u := s.put (temp K 0) (.scalar p.1)
  let t := u.put (temp K 1) (.scalar p.2)
  have hx : s.reg (argReg K 1)=.scalar p.1 := arg.1
  have hy : s.reg (argReg K 2)=.scalar p.2 := arg.2
  have e : Assignment.execute s [.copy (argReg K 1) (temp K 0),.copy (argReg K 2) (temp K 1)]=some t := by
    simp [Assignment.execute,Assignment.eval,u,t,hx,Store.put,Function.update_of_ne (apart 2 0),hy]
  refine ⟨t,(Assignment.sequence_runs _ _ e).1,?_,?_,?_⟩
  · simp only [t,u,Store.base,Store.put,Store.mk.injEq,and_true]
    funext i
    have ne (j : Fin 2) : Fin.castAdd 2 i ≠ temp K j := by
      intro eq
      have := congrArg Fin.val eq
      simp [temp] at this
      omega
    simp [Function.update_of_ne (ne _)]
  · simp [t,u,Store.extra,Store.put,temp,Function.update]
  · simp [t,u,Store.extra,Store.put,temp]

private theorem restore {s : Memory K F} (e : Fin 2 → Word) {p : Point}
    (hx : e 0=.scalar p.1) (hy : e 1=.scalar p.2) :
    ∃ t, (movePair K F false).Runs (s.extend e) t 4 s.size ∧ saved t.base=saved s ∧ Argument t.base p := by
  let m := s.extend e
  let t := (m.put (argReg K 1) (.scalar p.1)).put (argReg K 2) (.scalar p.2)
  have eval : Assignment.execute m [.copy (temp K 0) (argReg K 1),.copy (temp K 1) (argReg K 2)]=some t := by
    have x : m.reg (temp K 0)=.scalar p.1 := by simpa [m,temp,Store.extend] using hx
    have y : m.reg (temp K 1)=.scalar p.2 := by simpa [m,temp,Store.extend] using hy
    simp [Assignment.execute,Assignment.eval,t,Store.put,Function.update_of_ne (apart 1 1).symm,x,y]
  have base : t.base=load 2 p.2 (load 1 p.1 s) := by
    simp only [t,m,Store.base,Store.put,load,Store.extend,Store.mk.injEq,and_true]
    funext j
    by_cases h₂ : j=port 2
    · subst j; simp [argReg]
    by_cases h₁ : j=port 1
    · subst j; simp [argReg,Function.update,h₂]
    · simp [argReg,Function.update, h₁,h₂]
  refine ⟨t,(Assignment.sequence_runs _ _ eval).1,?_,?_⟩
  · rw [base,saved_load,saved_load]
  · rw [base]
    simp [Argument,Pair,Store.base,load,Store.put,port,Function.update]

def localEdit (P : Operations K F) (k : Key) (er : Bool) : Routine (Bank K) F :=
  let edit := Routine.seq (port 0) (chart k.1 k.2 K F) (P.modify k er)
  Routine.seq (argReg K 0) (movePair K F true)
    (Routine.seq (argReg K 0) (edit.bank 2) (movePair K F false))

private theorem local_runs {P : Operations K F} (h : Spec P I C) {B cr n p}
    (k : Key) (er : Bool) (s : Store (Bank K) F) (rep : I B cr (saved s.base))
    (cap : ∀ j, (B j).card ≤ n) (arg : Argument s.base p)
    (leg : (editOp er (transform k.1 k.2 p)).legal (B k)) :
    ∃ t credit cost, (localEdit P k er).Runs s t cost (C*(1+n)) ∧
      I (Function.update B k ((editOp er (transform k.1 k.2 p)).apply (B k))) credit (saved t.base) ∧
      Argument t.base p ∧ cost+credit ≤ cr+C*logBudget (B k).card+23 := by
  obtain ⟨b,bk,base,hx,hy⟩ := backup arg
  obtain ⟨v,rot,held,xy,_⟩ := chart_runs k.1 k.2 (base ▸ arg)
  obtain ⟨u,credit,cost,run,post,pay⟩ := h.modify k er B cr v _ n (held ▸ base ▸ rep) cap leg xy
  have first := Routine.seq_runs (port 0) rot run
  have protectedCall := (Routine.seq (port 0) (chart k.1 k.2 K F) (P.modify k er)).bank_runs b.extra first
  rw [Store.extend_base] at protectedCall
  obtain ⟨t,rs,pres,out⟩ := restore (s:=u) b.extra hx hy
  have before : s.size≤C*(1+n) := h.size _ _ _ _ rep cap
  have same : b.base.size=s.size := congrArg Store.size base
  have after := run.output_size
  refine ⟨t,credit,cost+23,(Routine.seq_runs _ bk (Routine.seq_runs _ protectedCall rs)).mono (by omega) (by omega),
    pres ▸ post,out,by omega⟩

def pass (P : Operations K F) (er : Bool) : List Key → Routine (Bank K) F
  | [] => Routine.skip _ _
  | k::ks => Routine.seq (argReg K 0) (localEdit P k er) (pass P er ks)

private def pending (S T : Finset Point) (ks : List Key) : Family :=
  fun k => if k ∈ ks then charts S k else charts T k

private theorem edit_chart (er : Bool) (k : Key) (p : Point) (S : Finset Point) :
    (editOp er (transform k.1 k.2 p)).apply (charts S k) = charts ((editOp er p).apply S) k := by
  cases er
  · exact (chartInsert ..).symm
  · exact (chartErase ..).symm

private theorem pass_runs {P : Operations K F} (h : Spec P I C) {S p}
    (er : Bool) (leg : (editOp er p).legal S) (ks : List Key) (nodup : ks.Nodup)
    {cr} {s : Store (Bank K) F} (arg : Argument s.base p)
    (rep : I (pending S ((editOp er p).apply S) ks) cr (saved s.base)) :
    ∃ t credit cost, (pass P er ks).Runs s t cost (C*(1+(S.card+1))) ∧
      I (charts ((editOp er p).apply S)) credit (saved t.base) ∧
      cost+credit ≤ cr+ks.length*(C*logBudget S.card+24) := by
  let T := (editOp er p).apply S
  have sz : T.card ≤ S.card+1 := by
    cases er
    · exact Finset.card_insert_le ..
    · exact (Finset.card_erase_le ..).trans (Nat.le_succ _)
  have cap (ls : List Key) (k : Key) : (pending S T ls k).card ≤ S.card+1 := by
    by_cases hk : k ∈ ls <;> simp [pending,charts,hk,sz]
  induction ks generalizing cr s with
  | nil =>
    have eq : pending S T [] = charts T := by funext j; simp [pending]
    have r : I (charts T) cr (saved s.base) := eq ▸ rep
    refine ⟨s,cr,0,(Routine.skip_runs _).mono le_rfl ?_,r,by simp⟩
    exact h.size _ _ _ _ rep (cap [])
  | cons k ks ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nodup
    let B := pending S T (k::ks)
    have unedited : B k = charts S k := by simp [B,pending]
    have legal : (editOp er (transform k.1 k.2 p)).legal (B k) := by
      rw [unedited]
      cases er <;> simpa [editOp,HullOp.legal,charts] using leg
    have next : Function.update B k ((editOp er (transform k.1 k.2 p)).apply (B k)) = pending S T ks := by
      funext j
      by_cases hj : j=k
      · subst j; simp [unedited,edit_chart,pending,fresh,T]
      · simp [B,pending,hj]
    obtain ⟨u,c₁,t₁,r₁,rep₁,arg₁,b₁⟩ := local_runs h k er s rep (cap _) arg legal
    rw [next] at rep₁
    obtain ⟨v,c₂,t₂,r₂,rep₂,b₂⟩ := ih tail arg₁ rep₁
    have card : (B k).card=S.card := unedited ▸ chartCard S k.1 k.2
    change t₁+c₁ ≤ cr+C*logBudget (B k).card+23 at b₁
    rw [card] at b₁
    refine ⟨v,c₂,_,(Routine.seq_runs _ r₁ r₂).mono le_rfl (by simp),rep₂,?_⟩
    rw [List.length_cons,Nat.succ_mul]
    omega

/-- Execute the eight rotations and chart edits using two extra registers. -/
def store (P : Operations K F) : ChartStore (K+2) F where
  vertical k b := (P.vertical k b).bank 2
  contact k b := (P.contact k b).bank 2
  edit er := pass P er order

def invariant (I : FamilyRep K F) : Rep (K+2) F :=
  fun S cr m => I (charts S) cr m.base

private theorem bank_reply {s : Memory K F} {a} (out : PointReply s a) (e : Fin 2 → Word) :
    PointReply (K:=K+2) (s.extend e) a := by
  have get (j : Fin 9) : (s.extend e).reg (port (K:=K+2) j) = s.reg (port j) :=
    by change Fin.addCases (motive:=fun _ => Word) s.reg e (Fin.castAdd 2 (port j)) = _; simp
  cases a with
  | none => exact (get 0).trans out
  | some p => exact ⟨(get 0).trans out.1,(get 1).trans out.2.1,(get 2).trans out.2.2⟩

/-- Charge each chart against its pre-edit size. A transient chart can contain
one extra point during insertion. The common constant covers that peak as well. -/
theorem store_spec {P : Operations K F} (h : Spec P I C) :
    (store P).Spec (invariant I) (8*(C+24)) := by
  have factor : C ≤ 8*(C+24) := by omega
  refine ⟨h.initial,?_,?_,?_,?_⟩
  · intro S cr m rep
    exact (h.size _ _ _ _ rep (fun k => (chartCard S k.1 k.2).le)).trans (Nat.mul_le_mul_right _ factor)
  · intro S cr
    constructor
    intro k b s x rep arg
    obtain ⟨u,a,run,post,valid,out⟩ := (h.vertical S cr).query k b (Store.base (K:=2) s) x rep arg
    have r := (P.vertical k b).bank_runs (Store.extra (K:=2) s) run
    rw [Store.extend_base] at r
    exact ⟨_,a,r.mono (Nat.mul_le_mul_right _ factor) (Nat.mul_le_mul_right _ factor),
      show I _ _ (saved (Store.base (K:=2) (u.extend (Store.extra (K:=2) s)))) from (Store.base_extend ..) ▸ post,valid,bank_reply out _⟩
  · intro S cr
    constructor
    intro k b s q rep arg
    obtain ⟨u,a,run,post,out,valid⟩ := (h.contact S cr).query k b (Store.base (K:=2) s) q rep arg
    have r := (P.contact k b).bank_runs (Store.extra (K:=2) s) run
    rw [Store.extend_base] at r
    exact ⟨_,a,r.mono (Nat.mul_le_mul_right _ factor) (Nat.mul_le_mul_right _ factor),
      show I _ _ (saved (Store.base (K:=2) (u.extend (Store.extra (K:=2) s)))) from (Store.base_extend ..) ▸ post,bank_reply out _,valid⟩
  · intro er S cr s p rep leg arg
    have eq : pending S ((editOp er p).apply S) order = charts S := by
      funext k; simp [pending,full]
    change I (charts S) cr (saved (Store.base (K:=2) s)) at rep
    obtain ⟨u,credit,cost,run,post,pay⟩ := pass_runs h er leg order distinct (s:=s) arg (eq ▸ rep)
    have pos : 1 ≤ logBudget S.card := Nat.le_add_right 1 _
    change cost+credit ≤ cr+8*(C*logBudget S.card+24) at pay
    refine ⟨u,credit,cost,run.mono le_rfl ?_,post,pay.trans ?_⟩ <;> nlinarith

end DCH.Primal.Physical.ChartEdits
