module

public import DCH.Merger.Machine.ScanPivotJoinRebase
public import DCH.Merger.Machine.ScanPivotJoinDriver
import Mathlib.Tactic

/-! One costed cached probe supplies either the exact continuation or the actual pivot, both retained children and the report handle. The eight extra units in the success branch cover both 13-step flank reads, the locator and the new endpoint fields at 32 ticks per unit. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


open ProbeTree ProbeTree.Replay ProtectedSearch TreeSplitter CandidateWindow

variable {S T : Finset Point} {G : Finset Shortcut} {p q : SiteEnd S T G}
  {s : PayloadState S} {a b : ℕ} {start : Bool} {heap : Storage} {loc : Point → ℕ}
  {xs : List ℕ} {f : PayloadQuery s p q}

structure Fork (heap : Storage) (loc : Point → ℕ) (xs : List ℕ) (z : PayloadPivot f)
    (u : ℕ) : Prop where
  row : decode heap u=some (view z.row)
  label : FingerTree.Code.read heap u 2=some (.ptr (loc z.row.p))
  left : Window heap loc z.left (xs.take (z.rank+1))
  right : Window heap loc z.right (xs.drop z.rank)
  endpoints : (xs.take (z.rank+1)).head?=xs.head? ∧ (xs.take (z.rank+1)).getLast?=some u ∧
    (xs.drop z.rank).head?=some u ∧ (xs.drop z.rank).getLast?=xs.getLast?

def Split (heap : Storage) (loc : Point → ℕ) (xs : List ℕ) (cache : Cache) (z : PayloadPivot f)
    (work : ℕ) :=
  ∃k u,Cache.Exec heap p.redExit q.blueExit (.found (.cell u)) k cache ∧
    Fork heap loc xs z u ∧ work=k+8 ∧
    ∃i,Driver.Execute heap p.redExit q.blueExit (.found (.cell u)) i (Driver.encode cache) ∧
      i+64≤32*work

def Suspended (heap : Storage) (loc : Point → ℕ) (xs : List ℕ) (cache : Cache)
    (a b : ℕ) (z : PayloadPause f) (work : ℕ) :=
  ∃k c ptr,Cache.Exec heap p.redExit q.blueExit (.pause c ptr) k cache ∧
    mount xs a b false (numericToken z.saved)=.paused xs.head? xs.getLast? c ptr ∧
    Window heap loc z.saved.rows xs ∧ Prepared z.saved a b false ∧ work=k+4 ∧
    ∃i state,Driver.Execute heap p.redExit q.blueExit (.pause state) i (Driver.encode cache) ∧
      Driver.encode (mount xs a b false (numericToken z.saved))=.held xs.head? xs.getLast? state ∧
      i+16≤32*work

theorem fork (win : Window heap loc s.rows xs) (h : Prepared s a b start) (z : PayloadPivot f) :
    ∃k,Split heap loc xs (mount xs a b start (numericToken s)) z k ∧
      k≤opening s a b start+44*f.answer.2+8 := by
  obtain ⟨k,run,_,fee⟩ := work win h f.change f.bits
  have obs := reply_split (sl:=s.rows) z.observed
  obtain ⟨u,same,key,name⟩ := win.read z.bound
  rw [obs,ProbeTree.Junction.observed,same] at run
  rw [obs,ProbeTree.Junction.charged,Nat.add_zero] at fee
  have bound : z.rank<xs.length := by rw [win.length];exact z.bound
  have eq : xs[z.rank]=u := Ptr.cell.inj ((row_real bound).symm.trans same)
  obtain ⟨l,r⟩ := win.children z
  obtain ⟨i,loop,price⟩ := Driver.run (execute win h run)
  refine ⟨_,⟨_,u,execute win h run,⟨key,name,l,r,eq ▸ endpoints bound⟩,rfl,
    ⟨i,loop,by omega⟩⟩,?_⟩
  rw [PayloadQuery.answer,clock]
  exact Nat.add_le_add_right fee _

theorem suspend (win : Window heap loc s.rows xs) (h : Prepared s a b start) (z : PayloadPause f) :
    ∃k,Suspended heap loc xs (mount xs a b start (numericToken s)) a b z k ∧
      k+opening z.saved a b false≤opening s a b start+44*f.answer.2+4 := by
  obtain ⟨k,run,ready,fee⟩ := pause win h z
  obtain ⟨i,loop,price⟩ := Driver.run (execute win h run)
  exact ⟨_,⟨_,_,_,execute win h run,rfl,win,ready,rfl,
    ⟨i,_,loop,rfl,by omega⟩⟩,
    show k+4+credit z.saved a b≤_ by omega⟩

end DCH.Merger.Physical.PaperReplace.Direct.Junction
