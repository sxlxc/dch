module

public import DCH.Merger.Machine.LostEqualityEventData
public import DCH.Merger.Machine.ReplaceCertificateCommit

/-! From four input shell pointers, load the source coordinates and
compute the homogeneous intersection using the existing pointer
program. Stored geometric points are proof data, not inputs to the
arithmetic routine. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open CertificateDifference (Column Proposal)
open BridgeCode.Capture
open scoped Classical

/-- Constant sized output of an edge scan in left/right source order. -/
structure Shells where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def shells (p : Proposal) : Shells := ⟨p.a.addr,p.b.addr,p.c.addr,p.d.addr⟩

def Shells.load (x : Shells) (s : Mem) : Mem :=
  let a := ((s.put 10 (.ptr x.a)).put 11 (.ptr x.b)).put 12 (.ptr x.c)
  (((a.put 13 (.ptr x.d)).put 14 (.ptr x.a)).put 15 (.ptr x.a)).put 4 (.scalar 0)

def Shells.support (x : Shells) (num den : ℝ) : Support := ⟨x.a,x.b,x.c,x.d,num,den⟩

def supportOf (p : Proposal) := (shells p).support p.edges.num p.edges.denom

def computeSupport : Code := .seq sample CertificateDifference.arithmetic

/-- Seven register transfers on entry and two scalar reads on return. -/
def measureCost := 7+computeSupport.cost+2

def Shells.Measured (x : Shells) (s : Mem) (out : Support) : Prop :=
  ∃t : Mem,(computeSupport.code 5).Runs (x.load s) t computeSupport.cost s.size ∧ t.heap=s.heap ∧
    ∃num den,t.reg 30=.scalar num ∧ t.reg 31=.scalar den ∧ out=x.support num den

theorem measure_support (p : Proposal) (s : Mem) (payloads : ∀i,HasPayload s.heap (p.cells i)) :
    (shells p).Measured s (supportOf p) := by
  let m := (shells p).load s
  have cur : Cursors p.cells 0 m := by
    refine ⟨?_,?_⟩
    · change Word.scalar 0=Word.scalar (2*0)
      rw [mul_zero]
    · intro i;fin_cases i <;> rfl
  obtain ⟨u,rd,heap,_,typed⟩ := sample_all p.cells 0 m payloads cur
  obtain ⟨t,arithmetic_,same,_,num,den,_⟩ := CertificateDifference.arithmetic_exec typed
  have run : computeSupport.exec m=some t := by simp only [computeSupport,Script.exec,rd,Option.bind_some,arithmetic_]
  exact ⟨t,(computeSupport.sound 5 run).1,same.trans heap,p.edges.num,p.edges.denom,num,den,rfl⟩

theorem support_faces {p : Proposal} {h : Storage} {id : ℕ} {x : ℝ}
    {src : Bool→List Physical.Cell}
    (written : (supportOf p).Written h id) (pair : CertificateDifference.Sweep.SourcePair (src false) (src true) p)
    (meet : p.edges.Meets x) :
    BirthFaces h src id x ∧ Column h (id,x) ∧ RefAt h id := by
  obtain ⟨pos,eq⟩ := p.edges.homogeneous meet
  exact ⟨⟨⟨{p with row:=id},rfl,meet,⟨pair.left,pair.right⟩,written.a,written.b,written.c,written.d⟩⟩,
    written.column pos eq⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex
