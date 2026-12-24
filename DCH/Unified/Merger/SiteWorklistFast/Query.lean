module
public import DCH.Unified.Merger.SiteWorklistFast.Arm
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklistFast
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open CertRefine hiding Row
open SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (firstPtr lastPtr values)
open SplitterFast (fastSplitter)
open SiteWorklist (Site SiteRow Kind Row State Code Micro Loaded pop push Regs Memory Machine bank
  view embed low seq branch embed_runs port_eq saved call_runs oracle cost load load_runs Ready
  weight mass reserve Context Projection Projected project projectCost project_runs Wires write
  putRow write_exec wiresR wiresL wiresOut forkStep paused fork_exec publish_exec eligible init
  archived archiveWires finish Atlas units mass_append reserve_append vertical)
open scoped Classical

def query : Machine := seq (embed arm) <| seq (embed (load.toRoutine 33))
  ((fastSplitter.query oracle).bank 16)

def price (x : Site) := rate * (opening x + 1 + fastSplitter.C) + 5

def Cut (s : Splitter.Mem) (l r : Entries) (m : Item) (f : Rows 10) (z : ℕ) : Prop :=
  s.reg 29 = .scalar 1 ∧ Splitter.Full.pivot s m ∧ ∃ a b p q, s.heap = a ∪ b ∪ f ∧
    a.Disjoint b ∧ (a ∪ b).Disjoint f ∧ Rep (s.reg 0) (s.reg 24) (s.reg 25) l p a ∧
    Rep (s.reg 7) (s.reg 8) (s.reg 9) r q b ∧
    z = fastSplitter.openPhi l p + fastSplitter.openPhi r q

theorem cut_of_output {s l r m f k z} (out : Splitter.Full.Output s l r m f k)
    (val : z = k + SplitterFast.sizeCredit l.length + SplitterFast.sizeCredit r.length) :
    Cut s l r m f z := by
  obtain ⟨flag,piv,a,b,p,q,h,d,sep,u,v,fee⟩ := out
  refine ⟨flag,piv,a,b,p,q,h,d,sep,u,v,?_⟩
  rw [val,fee,Nat.mul_add,fastSplitter.openPhi_spec,SplitterFast.openPhi,SplitterFast.openPhi,
    SplitterFast.scale];omega

variable {s : Memory} {x : Site} {a f : Rows 10} {c : ProtectedColoring x.inner.length}

private theorem bill {k w p z input fee cap r : ℕ} (pos : 1 ≤ r)
    (first : k+p ≤ input+fee+1) (second : w+r*z ≤ r*(p+cap)) :
    k+1+(3+1+w)+r*z ≤ r*input+(r*(fee+1+cap)+5) := by
  have h := Nat.mul_le_mul_left r first
  have h' := Nat.le_mul_of_pos_left k pos
  simp only [Nat.mul_add] at h second ⊢
  omega

theorem query_runs (ld : Loaded (view s) x.cell) (nil : (view s).reg 33 = .nil)
    (ok : Compatible x a c) (heap : s.heap = a ∪ f) (sep : a.Disjoint f)
    (ready : Ready f x c) :
    ∃ t z work, query.Runs s t work (f.keys.card + room x) ∧
      SplitterFast.Answer fastSplitter.closed x.inner c (low (view t)) f z ∧
      saved (view s) (view t) ∧ work+rate*z ≤ rate*x.phi + price x := by
  obtain ⟨l,r,red,blue,face,geo⟩ := ready
  obtain ⟨u,h,old,p,k,go,hu,d,tree,hist,save,fee⟩ := arm_runs ld nil ok heap sep
  obtain ⟨v,start,ev⟩ := embed_runs (s:=s) go
  subst u
  obtain ⟨y,move,hy,root,left,right,keep⟩ := load_runs
    ((save 35 (by decide)).trans ld.left) ((save 36 (by decide)).trans ld.right) face hu d
  obtain ⟨m,prep,eq⟩ := embed_runs (s:=v) move
  subst y
  have tr : fastSplitter.closed ((low (view m)).reg 0) x.inner old p h :=
    root.symm ▸ tree
  have orc : Oracle oracle cost f ((low (view m)).reg 4) ((low (view m)).reg 5)
      x.inner c := by
    change Oracle oracle cost f ((view m).reg 4) ((view m).reg 5) _ _
    rw [left,right];exact geo.correct
  obtain ⟨b,z,w,run,ans,bound⟩ := SplitterFast.query_base_runs tr (hy.trans hu) d hist orc
  let state := m.base (R:=Color.R) (K:=16)
  have same : low (view m) = Splitter.ClosedTree.base state := by
    have e : (low (view m)).reg = (Splitter.ClosedTree.base state).reg :=
      funext fun i => (port_eq m i).symm
    exact congrArg (fun g => (⟨g,m.heap⟩ : Splitter.Mem)) e
  obtain ⟨extra,call⟩ := run (state.extra (R:=32))
  rw [same,Splitter.ClosedTree.base,Store.extend_base] at call
  obtain ⟨t,final,out,last⟩ := call_runs (s:=m) call
  rw [←show low (view t) = b from out.trans (Store.base_extend ..)] at ans
  have sz : (view v).size ≤ f.keys.card+room x := start.output_size
  exact ⟨t,z,_,(Routine.seq_runs (bank 33) start (Routine.seq_runs (bank 33) prep final)).mono
    le_rfl (max_le le_rfl (max_le sz le_rfl)),ans,(save.trans keep).trans last,
    bill (r:=rate) (by unfold rate;omega) fee bound⟩

theorem forced_split {t : State} {z : ℕ}
    (ans : SplitterFast.Answer fastSplitter.closed x.inner c (low t) f z)
    (available : ∃ i, c.Uncolored i) :
    ∃ i m, c.Uncolored i ∧ x.inner[i-1]? = some (Item.key m,m.payload) ∧
      Cut (low t) (x.inner.take i) (x.inner.drop (i-1)) m f z := by
  rcases ans with ⟨_,no,_⟩ | hit
  · exact (no _ available.choose_spec).elim
  obtain ⟨i,m,h,e,k,out,val⟩ := hit
  exact ⟨i,m,h,e,cut_of_output out val⟩

end DCH.Unified.Merger.SiteWorklistFast
