module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverCursor
import Mathlib.Tactic

/-! One physical driver query covers both logical replies and leaves the split credit available if a candidate was found. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Driver
open Shadow Direct.Junction

open OracleArray OracleArray.ProbeTree.Junction
variable {X : Finset Point} {sl : Slice (SiteInput X)} {loc : Point → ℕ}
variable {xs : List ℕ} {h : Storage} {a : Ptr}

open OracleArray.ProbeTree
variable {red blue : Option Point}

open Dynamic

variable {k j u : Storage} {b : FBody} {w : Word} {n m : ℕ}

open Historical Ordinary
variable {T : Finset Point} {G : Finset Shortcut} {p q : SiteEnd X T G}
  {ps : PayloadState X} {call : PayloadQuery ps p q} {ix : Ordinary.Index}
  {spent : ℕ} {old : Ptr → Bool × Bool} {s t : Mem}

/-- The driver returns either a saved finger, or the retry and cut
obligations that must be implemented after finding a candidate. -/
def Reply (h : Storage) (loc : Point→ℕ) (xs : List ℕ) (old : Ptr→Bool×Bool) (ix : Ordinary.Index)
    (call : PayloadQuery ps p q) (t : Mem) (k due : ℕ) : Prop :=
  (∃v : PayloadPause call,∃out : Ordinary.Index,∃u,t.reg 141=.scalar 0 ∧
    At t xs out.finger ∧ Pause h xs old ix v out k ∧ Loaded xs out u (numericToken v.saved) ∧
    due=1000*credit out u (numericToken v.saved)) ∨
  (∃v : PayloadPivot call,∃out b j i,t.reg 141=.scalar (-1) ∧
    Retry ix.tree ps.rows.size old (Direct.Junction.evaluate h p.redExit q.blueExit) 1 i b ∧
    Dynamic.AtRank ix.tree ps.rows.size i out j ∧ Cut h loc xs old ix v out (k+b+j) ∧
    due=1000*(b+j)+1000*credit (close out.left) 0 (numericToken (.fresh v.left))+
      1000*credit (close out.right) 0 (numericToken (.fresh v.right)))

theorem response (win : Direct.Junction.Window s.heap loc ps.rows xs)
    (ready : Loaded xs ix spent (numericToken ps)) (prev : Marks ps.rows.size (row xs) old ps.old)
    (args : InputsAt s xs p.redExit q.blueExit) (state : At s xs ix.finger) (call : PayloadQuery ps p q) :
    ∃t k due,query.Runs s t (1000*k+4) s.size ∧ Same s t ∧
      Reply s.heap loc xs old ix call t k due ∧
      1000*k+4+due≤1000*credit ix spent (numericToken ps)+20000000*call.answer.2+4 := by
  rcases call.dichotomy with ⟨⟨v⟩⟩|⟨⟨v⟩⟩
  · obtain ⟨t,out,k,u,run,frame,_,signal,after,act,keep,bill⟩ := paused win ready prev args state v
    exact ⟨t,k,_,run,frame,.inl ⟨v,out,u,signal,after,act,keep,rfl⟩,bill⟩
  obtain ⟨t,out,k,b,j,i,run,frame,signal,find,rank,cut,bill⟩ := detected win ready prev args state v
  refine ⟨t,k,_,run,frame,.inr ⟨v,out,b,j,i,signal,find,rank,cut,rfl⟩,?_⟩
  simp only [←Nat.add_assoc]
  exact bill

end Driver

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
