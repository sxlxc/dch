module
public import DCH.Unified.Merger.SplitterFast.Loop
public import DCH.Unified.Merger.SplitterFast.Delete
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SplitterFast
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem
open FingerTree24SplitJoin (Rep C_split)
open scoped Classical


def Single : Body := fun v es c z a =>
  ∃ xs p m, ∃ eq : values xs = es, OpenShape (v 0) xs p a ∧
    v 24 = firstPtr xs ∧ v 25 = lastPtr xs ∧
    Live xs a v (reindex c (size_eq eq)) m ∧ z = closedSinglePhi xs.length p m

variable {s u : Mem} {v : Regs} {xs : List Item} {a f : Rows} {p m cost phi : ℕ}
  {es : Entries} {old c : ProtectedColoring es.length} {o : Program}

theorem Single.ready (rep : Single v es old phi a) (k : Restored u s v false)
    (heap : s.heap = a ∪ f) (dis : a.Disjoint f) :
    ∃ xs p m, ∃ eq : values xs = es, Ready s xs p a f ∧
      Live xs a s.reg (reindex old (size_eq eq)) m ∧ phi = closedSinglePhi xs.length p m := by
  obtain ⟨ys,q,j,e,b,l,r,h,val⟩ := rep
  exact ⟨ys,q,j,e,⟨by rw [k.same 0 (by decide)];exact b,heap,dis,
    (k.same 24 (by decide)).trans l,(k.same 25 (by decide)).trans r,k.nil,k.unit⟩,h.same k.same,val⟩

def singleEnd := branch 21 27 (liftCode (pack false)) finishSingle
def querySingle (o : Program) := seq (search o) singleEnd
def singleFee := K_step + cutFee + 40

theorem end_runs (b : Ready s xs p a f) (eq : values xs = es)
    (res : Terminal xs a s.reg (reindex c (size_eq eq)) m) :
    ∃ t z w, Run singleEnd s t w (f.keys.card+2*es.length+3) ∧
      Answer (Wrapped false Single) es c t f z ∧
      w+z ≤ closedSinglePhi xs.length p m + cutFee + 30 := by
  have sz := b.size_le
  rw [←size_eq eq]
  rcases res with ⟨nil,cov,live⟩|⟨i,hit,pt,near⟩
  · obtain ⟨t,h,run,out,d,flag,hdr⟩ := pack_runs false b.heap b.disj
    exact ⟨t,closedSinglePhi xs.length p m,_,(Run.yes (nil.trans b.null.symm) (lifted run)).mono
      le_rfl (by omega),.inl ⟨flag,cov,h,out,d,_,_,hdr,xs,p,m,eq,b.shape,b.left,b.right,live,rfl⟩,
      by omega⟩
  · obtain ⟨lo,hi⟩ := hit.real
    have ne : s.reg 21 ≠ s.reg 27 := by rw [pt,ptr_item lo hi,b.null];simp
    obtain ⟨t,z,w,run,ans,fee⟩ := split_runs (closed:=Wrapped false Single) (c:=c) b eq hit pt near
    exact ⟨t,z,_,(Run.no ne run).mono le_rfl (by omega),ans,by omega⟩

theorem single_query (k : Restored u s v false) (rep : Single v es old phi a)
    (heap : s.heap = a ∪ f) (dis : a.Disjoint f) (hm : old.Shrinks c)
    (oracle : EntryOracle o cost f (s.reg 4) (s.reg 5) es c) :
    ∃ t z w, Run (querySingle o) s t w (f.keys.card+2*es.length+3) ∧
      Answer (Wrapped false Single) es c t f z ∧ w+(1+cost)*z ≤ (1+cost)*(phi+singleFee) := by
  obtain ⟨xs,p,m,eq,b,⟨l,r,act⟩,val⟩ := rep.ready k heap dis
  have world : World s xs a f p (reindex c (size_eq eq)) o cost := ⟨b,oracle.items eq⟩
  have live : Live xs a s.reg (reindex c (size_eq eq)) m := ⟨l,r,act.shrink hm⟩
  obtain ⟨y,j,w,go,out,ans,fee⟩ := search_runs world live (by simp [k.tag])
  obtain ⟨t,z,n,last,result,paid⟩ := end_runs (c:=c) out.tree eq ans
  rw [Nat.add_assoc] at paid
  have charge := Full.weighted (c:=cost) paid
  have sz := b.size_le
  rw [size_eq eq] at sz
  refine ⟨t,z,_,(go.seq last).mono le_rfl (by omega),result,?_⟩
  rw [val,singleFee]
  simp only [Nat.mul_add] at fee charge ⊢
  omega
