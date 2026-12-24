module
public import DCH.Unified.Merger.PhysMergerFinal.Entry
public import DCH.Unified.Merger.TwoPhaseEngine.FrontWire
import Mathlib.Tactic

/-! The edit prefix through the ordered queue and padded column tree.
The two passes share a heap. In particular the second pass obtains both
search roots from the locators saved by the first. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter
open ColumnRay MergerBands RetireQueue SideQueue Opening TwoPhaseEngine
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

abbrev Width := Entry.Width + FrontWire.N
abbrev Memory := Store Width 10
def reg (i : Fin 140) := Fin.castAdd FrontWire.N (SpineFront.arg i)
theorem room : R_core ≤ Width := Entry.room.trans (Nat.le_add_right ..)

def program (flip side : Bool) : Routine Width 10 :=
  .seq (reg 19) ((Entry.enter flip).bank FrontWire.N) (afterFrontWire (orderedPatch side))

def result (t : SpineFront.FrontMem) (v : Opening.Mem) (y z : State) : Memory :=
  let out := Banks.store (Banks.store v.reg y.reg y.heap).reg z.reg z.heap
  Banks.store t.reg out.reg out.heap

/-- All heaps, register banks, rows and credits are fixed before the
perturbation parameter is chosen. The temporary column tree is still live. -/
structure Work (root : ℕ) (I J : Inputs) (K G : Finset Point) (u : Name)
    (b flip : Bool) (p : Point) (xs : List Point) (h f : Heap) (s out : Memory) where
  t : SpineFront.FrontMem
  owned : Heap
  ext : Heap
  x : Data
  data : Data
  a : Anchors
  lo : Loc
  hi : Loc
  rows : List (Bool × SiteData)
  l : List ℕ
  right : List ℕ
  u' : Name
  vs : List Loc
  post : SpineFront.PostFront root I J K G u u' b flip p xs h f (Entry.loaded s.base) t
    owned ext x data a lo hi rows l right vs
  v : Opening.Mem
  y : State
  z : State
  hist : List (Bool × SiteData)
  m : ℕ
  gone : Finset ℕ
  g : Heap
  o : Heap
  q : ℕ
  output : out = result t v y z
  west : t.reg (SpineFront.arg 126) = .ptr lo.addr
  east : t.reg (SpineFront.arg 127) = .ptr hi.addr
  released : ReleasesAll (openStationary b) (frontRoute t) v 4667 t.size gone
  patch : Split z.heap o y.heap
  tree : Padded z (frontSource post).patch.rows q o
  budget : reserve (2+xs.length) q ≤ 4945 + TaggedBuild.rate*(3+xs.length)
  frame : Split y.heap g (ext ∪ f)
  pins : SpineFront.SurvivingCutPins data z.heap
  keys : g.keys = ((hist.map Prod.snd).flatMap SiteData.ids).toFinset
  unique : ((hist.map Prod.snd).flatMap SiteData.ids).Nodup
  queue : Worklist z.heap (hist.map Prod.snd)
  ordered : ∀ᶠ τ in levels, ∃ e : Stage2Input τ (frontSource post),
      e.state = frontState t ∧ e.rows = rows ∧ e.owned = owned ∧ e.ext = ext ∧
      e.frame = ext ∪ f ∧ OpenOrder e.toEngineInput v y hist m gone ∧
      (JoinedColors e.w.faces.part.live (e.sites.map reset) →
        OpeningHistory τ e.w.faces.part.live (hist.map Prod.snd))

def Pending (root : ℕ) (I J : Inputs) (K G : Finset Point) (u : Name)
    (b flip : Bool) (p : Point) (xs : List Point) (h f : Heap) (s out : Memory) :=
  Nonempty (Work root I J K G u b flip p xs h f s out)

def price (c a d : ℕ) := c + 4951 + 2*a + 3*d
abbrev rate := price SpineFront.C_front FrontWire.N TaggedBuild.rate
def space := SpineCore.C_spine + 4 + 3*C_col_space

private theorem total_time {w k c d n a : ℕ}
    (front : w ≤ c*(1+n)) (small : k ≤ 4945 + d*(3+n)) :
    w + 4 + 1 + (2*a+1+k) ≤ price c a d*(1+n) := by
  unfold price
  nlinarith

private theorem peak (I : Inputs) (xs : List Point) (f : Heap) :
    SpineFront.frontPeak I xs f + C_col_space*(3+xs.length) ≤
      space*(volume I + xs.length) + f.keys.card := by
  have pos : 1 ≤ volume I := by unfold volume; omega
  unfold SpineFront.frontPeak space
  nlinarith

variable {D : Directory} {root k : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f : Heap} {s : Memory}

set_option maxRecDepth 4096 in
theorem program_runs (rep : SpineCore.SpineCoreRep D root I K u k h)
    (edit : PerturbedEdit I K b p xs J G flip)
    (guards : SpineFront.EditGuards root u h I J K G b flip p xs)
    (sp : Split s.heap h f) (ptr : s.reg (reg 0) = .ptr (u p)) (top : s.reg (reg 9) = .ptr root)
    (dir : DirStored10 D f (I.points ∪ xs.toFinset))
    (pkt : Supplied D f (s.reg (reg 1)) flip xs) :
    let work := rate*(1+xs.length)
    let cap := space*(volume I + xs.length) + f.keys.card
    ∃ out, (program flip b).Runs s out work cap ∧ SweepAudit (program flip b) s out work cap ∧
      Pending root I J K G u b flip p xs h f s out := by
  intro work cap
  obtain ⟨t,go,owned,ext,x,data,a,lo,hi,rows,l,r,u',vs,post,west,east⟩ :=
    Entry.enter_runs (s:=s.base) rep edit guards sp ptr top dir pkt
  have legal := edit.pivot.2.2.2
  obtain ⟨v,y,z,hist,m,gone,g,o,q,j,run,_,rel,sp',pad,part,pins,keys,nd,queue,bill,spec⟩ :=
    frontOrderedPatch_runs post legal
  obtain ⟨_,e,_,eq,_,_,_,order,_⟩ := spec.exists
  have charge := order.bill
  rw [eq] at charge
  rw [charge] at bill
  have first := (Entry.enter flip).bank_runs s.extra go
  rw [Store.extend_base] at first
  have last := afterFrontWire_runs post legal west east s.extra run
  have full : (program flip b).Runs s (result t v y z) work cap :=
    (Routine.seq_runs (reg 19) first last).mono (total_time (a:=FrontWire.N) (d:=TaggedBuild.rate) (SpineFront.front_budget flip xs) (by omega))
      ((max_le (Nat.le_add_right ..) (Nat.add_le_add_right go.output_size _)).trans (peak I xs f))
  exact ⟨_,full,sweep_audit full,⟨t,owned,ext,x,data,a,lo,hi,rows,l,r,u',vs,post,
    v,y,z,hist,m,gone,g,o,q,rfl,west,east,rel,sp',pad,by omega,part,pins,keys,nd,queue,spec⟩⟩

end DCH.Unified.Merger.PhysMergerFinal.Start
