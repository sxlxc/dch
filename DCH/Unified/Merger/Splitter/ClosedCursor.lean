module
public import DCH.Unified.Merger.Splitter.ClosedPrepare
public import DCH.Unified.Merger.Splitter.ClosedPair
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter.ClosedTree
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut CertRefine
open OracleArray.ProbeTree ProtectedSearch
open scoped Classical

open Replay (Cursor Choice)

def Raw (s : Mem) (xs : List Item) : Cursor → Prop
  | .narrow l h => Bracket s xs l h .nil
  | .grow l h _ => Bracket s xs l h (.scalar 1)

def effort : Cursor → ℕ
  | .narrow l h => 10*(h-l)+40
  | .grow l _ _ => 20*l+40

def reserve : Cursor → ℕ
  | .narrow l h => 200*(h-l)
  | .grow l h _ => 400*(h-l)

def Good (n : ℕ) : Cursor → Prop
  | .narrow l h => l ≤ h ∧ h ≤ n
  | .grow l h z => l ≤ h ∧ n = h+l ∧ z = l+1

variable {s t : Mem} {xs : List Item} {p : ℕ} {a f : Rows} {cur : Cursor}
  {c : ProtectedColoring xs.length} {oracle : Program} {cost : ℕ}

theorem good (st : OracleArray.State c) : Good xs.length (Replay.atPos st) := by
  cases st with
  | narrow _ _ _ _ v => exact ⟨v.ordered,v.bounded⟩
  | grow _ _ _ _ v _ l r =>
    have := v.bounded
    exact ⟨v.ordered,by omega,l.symm⟩

theorem prepare_runs (o : OpenTreeRep s xs p a f) (raw : Raw s xs cur) (ok : Good xs.length cur) :
    ∃ t, prepareCode.Runs s t (effort cur) s.size ∧ Keep 10 s t ∧ Ready t xs cur := by
  cases cur with
  | narrow l h =>
    rw [Raw] at raw
    obtain ⟨u,go,k,x⟩ := seek_runs o raw ok.1 ok.2
    simp only [ite_true] at go x
    have eq : u.reg 8 = u.reg 27 := (raw.keep k).modeEq.trans ((k.reg 27 (by decide)).trans o.null).symm
    have br := Routine.branch_runs (b:=true) (c:=.equal 8 27) (Q:=Routine.seq 27 rightGoal.code retreatLoop)
      (by simp [Comparison.target,eq]) (Routine.skip_runs u)
    exact ⟨u,(Routine.seq_runs 27 go br).mono (by rw [effort];unfold mid;omega)
      (by rw [k.size];simp),k,raw.keep k,x⟩
  | grow l h z =>
    rw [Raw] at raw
    obtain ⟨ord,edge,_⟩ := ok
    obtain ⟨u,go,k,x⟩ := seek_runs o raw ord (by omega)
    simp only [reduceCtorEq,ite_false] at go x
    have b := raw.keep k
    obtain ⟨t,run,kt,out⟩ := right_runs (k.openRep (by decide) o) b x ord edge
    have br := Routine.branch_runs (b:=false) (c:=.equal 8 27) (P:=Routine.skip 32 10)
      (by simp [Comparison.target,b.modeEq,k.reg 27 (by decide),o.null]) run
    have all := k.trans kt (by decide)
    exact ⟨t,(Routine.seq_runs 27 go br).mono (by rw [effort];unfold back front;omega)
      (by rw [k.size];simp),all,raw.keep all,⟨(kt.reg 10 (by decide)).trans x.rank,
       (kt.reg 11 (by decide)).trans x.finger⟩,out⟩

def spanSize : Cursor → ℕ
  | .narrow l h | .grow l h _ => h-l

theorem span_eq (st : OracleArray.State c) : spanSize (Replay.atPos st) = st.width := by cases st <;> rfl

theorem paid {next : Cursor} (ok : Good xs.length cur)
    (later : Good xs.length next) (lt : spanSize next < spanSize cur)
    (go : Replay.step c.inspect cur = .next next) :
    effort next + reserve next + 120 ≤ reserve cur := by
  cases cur with
  | narrow l h =>
    rw [Good] at ok
    rw [Replay.step] at go
    split at go <;> first | contradiction | (cases go;simp only [spanSize,Good,reserve,effort] at lt later ⊢;omega)
  | grow l h z =>
    obtain ⟨_,_,rfl⟩ := ok
    rw [Replay.step] at go
    split at go
    · contradiction
    · contradiction
    · cases go
      simp only [spanSize,Good,reserve,effort] at lt later ⊢
      omega
    · dsimp only at go
      split at go <;> first | contradiction | (cases go;simp only [spanSize,Good,reserve,effort] at lt later ⊢;omega)

theorem Preserved.ready (k : Preserved s t) (r : Ready s xs cur) : Ready t xs cur := by
  cases cur <;> simp only [Ready] at r ⊢
  all_goals
    have b := r.1
    have br : Bracket t xs _ _ _ := ⟨(k.reg 6 (by decide)).trans b.low,
      (k.reg 7 (by decide)).trans b.high,(k.reg 8 (by decide)).trans b.modeEq,
      (k.reg 9 (by decide)).trans b.finger⟩
    first
    | exact ⟨br,(k.reg 10 (by decide)).trans r.2.rank,(k.reg 11 (by decide)).trans r.2.finger⟩
    | exact ⟨br,⟨(k.reg 10 (by decide)).trans r.2.1.rank,(k.reg 11 (by decide)).trans r.2.1.finger⟩,
        (k.reg 12 (by decide)).trans r.2.2.1,(k.reg 13 (by decide)).trans r.2.2.2⟩

def loadPair (i j : Fin 32) := ops [.micro (forward j 17),.micro (.copy j 16),
  .micro (.copy i 18),.ar .add 18 28 19]
def probeCode (oracle : Program) (i j : Fin 32) :=
  seq (liftCode (loadPair i j).code) (pairCode oracle)

theorem probe_runs (o : OpenTreeRep s xs p a f)
    (color : Oracle oracle cost f (s.reg 4) (s.reg 5) xs c)
    {i j : Fin 32} {k : ℕ} (ri : s.reg i = num k) (rj : s.reg j = ptr xs k)
    (ni : i.val < 16) (nj : j.val < 16) (bound : k ≤ xs.length) :
    ∃ t, Run (probeCode oracle i j) s t (2*cost+36) s.size ∧ Preserved s t ∧
      Seen t (ptr xs) k (probe c.inspect k) := by
  let u := (((s.put 17 (ptr xs (k+1))).put 16 (ptr xs k)).put 18 (num k)).put 19 (num (k+1))
  have run : (loadPair i j).code.Runs s u 8 s.size := by
    apply Op.sound
    simp +decide [loadPair,ops,Op.eval,forward_runs (y:=17) o.links bound rj o.left o.null,
      Assignment.eval,Arithmetic.eval,Step.exec,Store.put,Function.update_of_ne (show j ≠ 17 by omega),
      Function.update_of_ne (show i ≠ 16 by omega),Function.update_of_ne (show i ≠ 17 by omega),
      ri,rj,o.unit,u,num]
  have ku : Preserved s u := by
    refine ⟨rfl,fun i hi => ?_⟩
    simp [u,Store.put,Function.update_of_ne (show i ≠ 16 by omega),
      Function.update_of_ne (show i ≠ 17 by omega),Function.update_of_ne (show i ≠ 18 by omega),
      Function.update_of_ne (show i ≠ 19 by omega)]
  have co : Oracle oracle cost f (u.reg 4) (u.reg 5) xs c := by
    rw [ku.reg 4 (by decide),ku.reg 5 (by decide)];exact color
  have rd := co.inspect (ku.rep o) bound
  obtain ⟨t,go,keep,out⟩ := pair_runs (ku.rep o).null
    (by simp +decide [u,Store.put]) (by simp +decide [u,Store.put])
    (by simp +decide [u,Store.put]) (by simp [u,Store.put]) rd.1 rd.2
  exact ⟨t,((lifted run).seq go).mono (by omega) (by change max s.size s.size ≤ _;omega),
    ku.trans keep,out⟩

end DCH.Unified.Merger.Splitter.ClosedTree
