module

public import DCH.Unified.Merger.SiteWorklist.Arm
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

def query : Machine := seq (embed arm) <| seq (embed (load.toRoutine 33))
  ((physSplitter.query oracle).bank 16)

def rate := 1+cost
def price (x : Site) := rate * (opening x + 1 + physSplitter.C) + 5
def room (x : Site) := physSplitter.C * (1+x.inner.length)

def Ready (f : Rows 10) (x : Site) (c : ProtectedColoring x.inner.length) :=
  ∃ l r red blue, Facing f x.cell l r ∧ Coloring f l r x.inner c red blue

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
      Splitter.Full.Answer physSplitter.closed x.inner c (low (view t)) f z ∧
      saved (view s) (view t) ∧ work+rate*z ≤ rate*x.phi + price x := by
  obtain ⟨l,r,red,blue,face,geo⟩ := ready
  obtain ⟨u,h,old,p,k,go,hu,d,tree,hist,save,fee⟩ := arm_runs ld nil ok heap sep
  obtain ⟨v,start,ev⟩ := embed_runs (s:=s) go
  subst u
  obtain ⟨y,move,hy,root,left,right,keep⟩ := load_runs
    ((save 35 (by decide)).trans ld.left) ((save 36 (by decide)).trans ld.right) face hu d
  obtain ⟨m,prep,eq⟩ := embed_runs (s:=v) move
  subst y
  have tr : physSplitter.closed ((low (view m)).reg 0) x.inner old p h :=
    root.symm ▸ tree
  have orc : Oracle oracle cost f ((low (view m)).reg 4) ((low (view m)).reg 5)
      x.inner c := by
    change Oracle oracle cost f ((view m).reg 4) ((view m).reg 5) _ _
    rw [left,right];exact geo.correct
  obtain ⟨b,z,w,run,ans,bound⟩ := Splitter.Full.query_base_runs tr (hy.trans hu) d hist orc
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
    (ans : Splitter.Full.Answer physSplitter.closed x.inner c (low t) f z)
    (available : ∃ i, c.Uncolored i) :
    ∃ i m, c.Uncolored i ∧ x.inner[i-1]? = some (Item.key m,m.payload) ∧
      Splitter.Full.Output (low t) (x.inner.take i) (x.inner.drop (i-1)) m f z := by
  rcases ans with ⟨_,no,_⟩ | hit
  · exact (no _ available.choose_spec).elim
  exact hit

end DCH.Unified.Merger.SiteWorklist
