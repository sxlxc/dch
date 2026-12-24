module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Record
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Dispatch
import Mathlib.Tactic

/-! Dispatch by the actual flags, retaining a cut site or probing an entire
stationary cell. Relinked and new rows all belong to the next frame. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Forward
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Decode
open Fusion Refine
open FingerTree24Mut (Step)

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {W : EdgeWindows S (discretize T H)} {s v : State} {g h f : Heap} {b : Bool}
  {z : SiteData} {p q : Word} {j : Job S T H} {d : BandJob} {i : ℕ}
open GuardWindowBridge Schedule
variable {e f' : EdgeEquality S T H}
  {js more : List (Job S T H)} {os xs ys : List Op}
  {rs : List (Report S T H)} {bs : List (StoredBand S T H)}
open Mixed.Sweep (Item sites)
variable {items : List (Item S T H)} {ds es : List Signal}
  {done : List SiteData} {prior fresh : List Event} {base frame : Heap}
open DisjointCoreBack
open Mixed.Sweep (added)
variable {x : Data} {t : State} {item : Item S T H}
  {a c k : ℕ} {loc : Point → Loc}

open DCH.Unified.JoinDelete
open Mixed.Sweep (Input test checked check_runs remainder)

def bank (p : Machine) : Hardware := (((p.bank R_tp).bank R_tp).bank 9).bank 32

theorem bank_runs {m : Machine} (a b : Contact.Bank) (z : Aux) (r : Scratch) {cap : ℕ}
    (go : m.Runs s t k cap) :
    (bank m).Runs (load s a b z r) (load t a b z r) k cap :=
  (((m.bank R_tp).bank R_tp).bank 9).bank_runs r (((m.bank R_tp).bank R_tp).bank_runs z
    ((m.bank R_tp).bank_runs b (m.bank_runs a go)))

theorem check_test (d : Bool) (s : State) (z : SiteData) (a b : Contact.Bank) (u : Aux) (r : Scratch)
    (left : z.leftUsed = false) (right : z.rightUsed = false) :
    let t := load (checked d s z) a b u r
    t.reg (pin (slot (arg 4))) = t.reg (pin (port 7)) ↔ z.polarity = d := by
  have test := checked.test d s z a b .nil left right
  dsimp only at test ⊢
  rw [Mixed.Sweep.get,Mixed.Sweep.get] at test
  rw [get,get]
  exact test

def Budget (B : ℕ) (item : Item S T H) := 2*item.extra+2*B

def Ready (x : Data) (d : Bool) (τ : Params) (h g : Heap) (B : ℕ) : Item S T H → Prop
  | .previous .. => True
  | .stationary j _ => Forward.Available x (!d) h τ g j B

theorem Ready.move {d : Bool} {B : ℕ} (ok : Ready x d τ h g B item)
    (eq : f.lookup item.site.addr = g.lookup item.site.addr) : Ready x d τ h f B item := by
  cases item with
  | previous => trivial
  | stationary j m =>
    change f.lookup j.z.addr = g.lookup j.z.addr at eq
    apply Available.move ok <;> unfold field <;> rw [eq]

def dispatchOne (d : Bool) : Hardware := .seq (pin (port 27)) (bank (test d))
  (ifEq (pin (slot (arg 4))) (pin (port 7)) (bank keepPrior) cell)

def sweep (d : Bool) : Hardware := repeatWhileNeq (pin (port 0)) (pin (slot (arg 9)))
  (pin (port 27)) (dispatchOne d)

variable {d : Bool} {B : ℕ}

theorem dispatch (pre : Input x d τ h base s (item::items) prior)
    (data : Ribbon.Scanner x (!d) τ h S T H loc) (access : Ribbon.Locator x (!(!d)) τ loc)
    (search : Bool → Update.Query)
    (W : EdgeWindows S (discretize T H)) (a b : Contact.Bank) (old : Aux) (scratch : Scratch)
    (ok : Ready x d τ h s.heap B item) :
    ∃ t a' b' w r' frame ys fresh tested picked k,
      (dispatchOne d).Runs (load s a b old scratch) (load t a' b' w r')
        (k + extraRate*(1+B+picked)) (s.size + Budget B item) ∧
      Input x d τ h frame t items (fresh ++ prior) ∧
      Record x d h τ W base frame s t prior item ys fresh tested picked k ∧
      ∀ i ∈ (sites items).flatMap SiteData.ids, t.heap.lookup i = s.heap.lookup i := by
  have cur : s.reg (port 0) = .ptr item.site.addr := pre.head
  have rows : Worklist s.heap (item.site :: sites items) := pre.work
  have live : Region s.heap base (item.site.ids ++ (sites items).flatMap SiteData.ids) := pre.region
  obtain ⟨⟨_,_,_,_,_,_,rd,_⟩,_⟩ := id rows
  have start := bank_runs a b old scratch (check_runs d cur rd)
  have ptr := (checked.head d s item.site).trans cur
  have zero := (checked.saved d s item.site (arg 9) (by decide) (by decide)).trans pre.zero
  have hd := (checked.saved d s item.site (Emit.source 3) (by decide) (by decide)).trans pre.events
  have ready := pre.ready item List.mem_cons_self
  cases item with
  | previous z =>
    obtain ⟨pol,left,right⟩ := ready
    obtain ⟨t,frame,run,pos,tail,same,bank',rest,grow,pushed⟩ := previous_runs ptr zero rows live
    have branch := ifEq_true (Q:=cell) ((check_test d s z a b old scratch left right).mpr pol)
      (bank_runs a b old scratch run)
    have kept (i) (m : i ∈ (sites items).flatMap SiteData.ids) : t.heap.lookup i = s.heap.lookup i :=
      same _ fun eq => (List.nodup_append.mp live.unique).2.2 _
        (by simp [Item.site,site_parts] : z.addr ∈ (Item.previous (S:=S) (T:=T) (H:=H) z).site.ids) _ m eq.symm
    refine ⟨t,a,b,old,scratch,frame,[],[],0,0,72,?_,pre.tail rest grow.keep (pre.log.mono grow.keep)
      tail pos ?_ ?_ kept,.reverse grow ?_ same ?_,kept⟩
    · exact (Routine.seq_runs _ start branch).mono (by omega)
        (max_le (Nat.le_add_right ..) (max_le (Nat.le_add_right ..) (Nat.le_add_right ..)))
    · rw [bank',Function.update_of_ne (by decide : arg 9 ≠ arg 3)];exact zero
    · rw [bank',Function.update_of_ne (by decide : Emit.source 3 ≠ arg 3)];exact hd
    · simp only [Item.site] at pushed
      rw [checked.saved d s z (arg 3) (by decide) (by decide)] at pushed
      exact pushed
    intro i m ne
    exact (projected rest _ ((grow.domain _).mpr (.inl m))).trans (same _ ne)
  | stationary j m =>
    obtain ⟨pol,left,right,room,prep,res,cur'⟩ := ready
    have cap : Refine.peak base m + ((sites items).flatMap SiteData.ids).length + 10*probes [j] +
        10 + 2*B ≤ s.size + Budget B (.stationary j m) := by
      have space := Item.space (s:=s) (m:=m) (j:=j) live
      unfold Budget
      rw [Item.extra] at space ⊢
      omega
    obtain ⟨t,a',b',w,r',ys,fresh,rs,entries,k,batch,rest,phy,os,run,pos,nil,work,link,lg,reportsClean,
      reports,cols,num,parked,events,len,starts,pay,part,sites',size,ext,kept,reads,ptr',forest,turns,park,nd,sub,twins,carry,valid⟩ :=
      cell_of_routes (s:=checked d s j.z) (W:=W) data access live rows ptr zero pre.log hd room
        cap pre.inc prep res cur' search ok a b old scratch
    obtain ⟨frame,rem,grow,log⟩ := remainder (t:=t) pre.log lg part sites' ext (fun e m => (valid e m).1)
    have ne : j.z.polarity ≠ d := by rw [pol];simp
    have branch := ifEq_false (P:=bank keepPrior)
      (mt (check_test d s j.z a b old scratch left right).mp ne) run
    refine ⟨t,a',b',w,r',frame,ys,fresh,_,_,k+63,?_,pre.tail rem grow.keep log work ?_ ?_ ?_ kept,
      .scan reports cols num reportsClean parked events len starts pay part sites' size ?_ grow forest turns park ?_ (twins.move ?_) ?_ carry,kept⟩
    · exact (Routine.seq_runs _ start branch).mono (by omega)
        (max_le (Nat.le_add_right ..) (max_le (Nat.le_add_right ..) le_rfl))
    · exact pos
    · exact nil
    · exact link
    · intro ev m
      obtain ⟨ptr,sep,read⟩ := valid _ m
      refine ⟨ptr,sep,read.move ?_⟩
      have hit : ev.query.sep ∈ frame := (grow.domain _).mpr (.inl
        (List.mem_append_right _ (List.mem_map_of_mem m)))
      have key := (ext.domain ev.query.sep).mpr (.inl (List.mem_append_left _ (List.mem_map_of_mem m)))
      obtain ⟨_,rd'⟩ := Finmap.mem_iff.mp key
      exact (projected rem _ hit).trans (((swapSplit part).read (sites'.keep _ _ rd')).trans rd'.symm)
    · have ptr3 := ptr'
      rw [checked.saved d s j.z (arg 3) (by decide) (by decide)] at reads ptr3
      refine Segment.move (g:=t.heap) ⟨reads.tape,ptr3.trans (start_turn ..).symm,?_,?_⟩ ?_
      · simpa only [List.map_map,Function.comp_def,Signal.addr] using nd
      · simpa only [List.map_map,Function.comp_def,Signal.addr] using sub
      intro i m
      exact projected rem _ ((grow.domain _).mpr (.inl (List.mem_append_left _
        (List.mem_append_right _ m))))
    · intro i m
      exact projected rem _ ((grow.domain _).mpr (.inl (by simp [added,m])))
    intro z mz
    refine (reportsClean _ mz).move ?_
    intro i m
    have mem : i ∈ ys.flatMap SiteData.ids := List.mem_flatMap.mpr ⟨_,mz,m⟩
    exact projected rem _ ((grow.domain _).mpr (.inl (by simp [added,mem])))


end DCH.Unified.Merger.PhysMergerFinal.Start.Forward
