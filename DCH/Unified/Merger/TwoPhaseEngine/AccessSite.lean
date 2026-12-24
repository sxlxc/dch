module
public import DCH.Unified.Merger.TwoPhaseEngine.AccessSpawn
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Access
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase CertRefine
open SplitterFast (fastSplitter)
open TieBookWrapper (Heap Row Split)
open scoped Classical

open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false rCopy rCopy_runs)
open Shadow (lineWord)
open Archive (suspend clean Detached)
open FingerTree24SplitJoin (Rep)
open PerturbCmp

variable {s : State} {z : SiteData} {f : Heap} {c : ProtectedColoring z.entries.length}
    {p q l r : Word}

def CanDivide (s : State) (z : SiteData) (c : ProtectedColoring z.entries.length) (f : Heap)
    (l r : Word) (n : ℕ) (lane : List Loc) :=
  ∀ i x, c.Uncolored i → (z.entries.drop (i-1)).head? = some x →
    ∃ xs ys, Prepared s f z l r x.2 xs ys lane ∧ (xs ++ ys).length = n

theorem probeSite_runs {lane : List Loc} {n : ℕ} (cur : saved s anchor = .ptr z.addr)
    (flags : saved s (arg 1) = {z with closed := true}.flags) (nil : saved s (arg 9) = .nil)
    (rep : atTree s z c) (sp : Split s.heap z.storage f) (rows : Detached f z)
    (head : f.lookup z.addr = some (siteRow z p q l r))
    (oracle : SplitterIO.Oracle shadowOracle coreOracleCost f (lineWord (facingLine z.lo))
      (lineWord (facingLine z.hi)) z.entries c) (divide : CanDivide s z c f l r n lane) :
    ∃ t w sites, (probeSite z.closed).Runs s t w (s.size+6+fastSplitter.C*(1+z.entries.length)) ∧
      saved t = pushed s z sites ∧ DisjointCoreTwoPhase.Answer s t z c f l r n w sites ∧
      Faces (f.erase z.addr) sites ∧ Origins lane sites := by
  obtain ⟨u,j,k,one,keep,reply,fee⟩ := queryRoutine_runs cur rep sp rows.headers oracle
  have here : saved u anchor = .ptr z.addr := by rw [keep,cur]
  have zero : u.reg (slot (arg 9)) = .nil := by change saved u _ = _;rw [keep,nil]
  have sz := one.output_size
  rcases reply with ⟨flag,cov,h,hp,dis,tree⟩|⟨flag,i,x,a,b,m,o,hit,lk,rk,_,val,hp,d,dis,lt,rt,eq⟩
  · have part : Split u.heap h f := ⟨hp,dis⟩
    obtain ⟨t,two,bank,heap,_⟩ := Archive.pause_runs here (rows.lift part)
      (by rw [keep,flags]) j h
    have test : u.reg (port 29) = u.reg (slot (arg 9)) := zero.symm ▸ flag
    have last := rCopy_runs t (slot (arg 8)) (port 26)
    let v := t.put (port 26) (t.reg (slot (arg 8)))
    have kept : saved v = saved s := by
      rw [← keep,← bank]; funext i;exact Function.update_of_ne (apart i 26) ..
    have ptr : (low v).reg 26 = saved s (arg 8) := by rw [← keep,← bank];rfl
    obtain ⟨r,last_,rh,rg,rs⟩ := saveHeader_runs (s:=v) (by rw [kept,cur])
    have vh : r.heap = t.heap := rh
    have next : pauseSite.Runs u r 37 u.size :=
      (Routine.seq_runs (port 27) two (Routine.seq_runs (port 27) last last_)).mono
        le_rfl (by have := two.output_size;have : v.size = t.size := rfl;omega)
    have go := ifEq_true (Q:=Divide.spawn) test next
    rw [keep] at heap
    rw [kept] at rs
    rw [← rg] at ptr
    refine ⟨r,_,_,(Routine.seq_runs (port 27) one go).mono le_rfl (by omega),?_,
      .inl ⟨cov,u.reg (port 0),j,h,rfl,tree,?_,?_,ptr,?_⟩,by simp [Faces],by simp [Origins]⟩
    · exact rs
    · rw [vh,heap];exact rows.clean_split part _ _ _ _
    · rw [vh,heap];exact Finmap.lookup_insert _
    change k+1+(37+1) + (rate_sp*j + I_walk*z.inner.length) ≤ _
    rw [Nat.mul_succ] at fee
    omega
  have part : Split u.heap (a ∪ b) f := ⟨hp,dis⟩
  obtain ⟨xs,ys,can,len⟩ := divide i x hit rk
  have pay : (low u).reg 3 = x.2 := val
  rw [← pay] at can
  obtain ⟨t,left,right,two,bank,children,sl,res,faces,ori⟩ := Access.spawn_runs (i:=i)
    (u:=fastSplitter.openPhi (z.entries.take i) m) (v:=fastSplitter.openPhi (z.entries.drop (i-1)) o)
    (h₁:=a) (h₂:=b) here part head (can.bank keep)
  have test : u.reg (port 29) ≠ u.reg (slot (arg 9)) := by
    rw [zero,show u.reg (port 29) = .scalar 1 from flag];simp
  have go := ifEq_false (P:=pauseSite) test two
  rw [eq] at fee
  have paid := split_reserve hit a b ((low u).reg 0) ((low u).reg 7) fee
  refine ⟨t,_,_,(Routine.seq_runs (port 27) one go).mono le_rfl (by omega),?_,
    .inr ⟨u,i,x,a,b,m,o,left,right,rfl,hit,lk,rk,keep,val,part,d,lt,rt,children,sl.trans len,?_⟩,faces,ori⟩
  · exact bank.trans keep
  rw [res,Nat.add_assoc k 1,Nat.add_right_comm]
  exact Nat.add_le_add_right paid _

end DCH.Unified.Merger.TwoPhaseEngine.Access
