module

public import DCH.Hull.ChartEpochSeed
import Mathlib.Tactic

/-! Replay the functional local loader in its original order. Each
iteration reads the next record before calling the fixed insertion
routine. The entire old arena remains in the frame of every call. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Seed
open PointerMachine HeapFrame Parametric Kinetic Cslib.Algorithms.Lean
open scoped Classical

variable {K : ℕ} {S : ℕ → Type} {E : ℕ → ℕ} {U : EpochUpdates S E}
  {A : View S} {P : Stages S K} {j : ℕ}

theorem extent (seed : Seed U A P) {s : Buffer K} {a : S j} {cr own frame}
    (big : 256≤j) (fit : U.count a≤2^(j+1))
    (ready : Ready A P a cr ⟨s.base.extra,own⟩) (union : s.heap=own ∪ frame) :
    s.size≤P.room j+(frame : Rows 6).keys.card := by
  have cap : own.keys.card≤P.room j := seed.size big fit ready
  unfold Store.size
  rw [union,Finmap.keys_union]
  exact (Finset.card_union_le ..).trans (Nat.add_le_add_right cap _)

theorem replay_runs (seed : Seed U A P) (big : 256≤j) (s : Buffer K)
    {a : S j} {cr own old head} (ps : List Point)
    (ready : Ready A P a cr ⟨s.base.extra,own⟩) (union : s.heap=own ∪ old)
    (dis : own.Disjoint old) (cursor : Cursor old s ps head)
    (nd : ps.Nodup) (fresh : ∀p∈ps,p∉U.lines a) (fit : U.count a+ps.length≤2^(j+1)) :
    let v := ((U.loader j big).run ps a nd fresh (fun _ _ => trivial) fit).1
    ∃ t data c work, P.replay.Runs s t work (P.room j+old.keys.card) ∧
      t.heap=data ∪ old ∧ data.Disjoint old ∧ Ready A P v.ret c ⟨t.base.extra,data⟩ ∧
      t.reg (aux 0)=head ∧
      work+c≤cr+P.multiplier*v.time+ps.length*(P.slack*(j+1)+13)+1 := by
  induction ps generalizing s a cr own with
  | nil =>
    change U.count a+0≤_ at fit
    refine ⟨s,own,cr,1,(Routine.while_done cursor.done_).mono le_rfl
      (seed.extent (s:=s) big fit ready union),union,dis,ready,cursor.first,?_⟩
    omega
  | cons p ps ih =>
    have keep (i row) (rd : old.lookup i=some row) : s.heap.lookup i=some row := by
      rw [union,Finmap.lookup_union_right (fun h => dis i h (Finmap.mem_of_lookup_eq_some rd)),rd]
    obtain ⟨b,read_,heap,regs,arg,after⟩ := read_runs s cursor keep
    have live : Ready A P a cr ⟨b.base.extra,own⟩ := regs ▸ ready
    have absent := fresh p List.mem_cons_self
    have cap : U.count a+1≤2^(j+1) := by simp only [List.length_cons] at fit;omega
    let next := U.add a p big cap absent
    have ok := U.add_ok a p big cap absent
    have count : U.count next.ret=U.count a+1 := ok.1
    have lines : U.lines next.ret=Insert.insert p (U.lines a) := ok.2.1
    obtain ⟨u,h,c,k,run,mem,distinct,state,pay,_⟩ := seed.insert b.base
      (heap.trans union) dis live p big cap absent arg
    let z := u.extend b.extra
    have ins := P.add.bank_runs b.extra run
    rw [Store.extend_base] at ins
    have step := Routine.seq_runs (io 0) read_ ins
    have left : ∀ q∈ps,q∉U.lines next.ret := by
      intro q hq
      have ne : q≠p := fun e => (List.nodup_cons.mp nd).1 (e ▸ hq)
      simp [lines,ne,fresh q (.tail p hq)]
    have bound : U.count next.ret+ps.length≤2^(j+1) := by
      rw [count];simp only [List.length_cons] at fit;omega
    have live' : Ready A P next.ret c ⟨z.base.extra,h⟩ := by
      rw [show z.base=u from Store.base_extend ..]
      exact state
    have nodup := (List.nodup_cons.mp nd).2
    let rest := ((U.loader j big).run ps next.ret nodup left (fun _ _ => trivial) bound).1
    obtain ⟨t,data,credit,work,loop,image,separate,result,first,paid⟩ :=
      ih z live' mem distinct (after.bank u) nodup left bound
    have go := Routine.while_step cursor.go step loop
    have extent_ := seed.extent (s:=s) big (Nat.le_trans (Nat.le_add_right ..) fit) ready union
    have sz : z.size≤P.room j+old.keys.card := run.output_size
    refine ⟨t,data,credit,10+1+k+2+work,go.mono le_rfl ?_,image,separate,result,first,?_⟩
    · change max (max s.size _) (max z.size _)≤_
      omega
    · change _≤cr+P.multiplier*(next.time+rest.time+1)+
        (p::ps).length*(P.slack*(j+1)+13)+1
      change k+c≤cr+P.multiplier*next.time+P.slack*(j+1) at pay
      change work+credit≤c+P.multiplier*rest.time+ps.length*(P.slack*(j+1)+13)+1 at paid
      rw [List.length_cons,Nat.succ_mul,Nat.mul_add,Nat.mul_add]
      omega

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Seed
