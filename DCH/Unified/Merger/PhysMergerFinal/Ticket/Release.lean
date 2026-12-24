module
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Output
public import DCH.Unified.Merger.TwoPhaseEngine.ScanInventory
import Mathlib.Tactic

/-! Release the unordered sweep log and its dividers before emitting in geometric order. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open DCH.Unified.JoinDelete
open Fusion
open Reverse (Entry Sheet Links Fits EventAt)
open Launch (oldInner edited family)
open CertRefine.Seed (Contains)
open GuardWindowBridge Schedule DisjointCoreBack
open FingerTree24Mut (Step)
open Contact (firstNode lastNode far separator divider)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory}
  {w : Work root I J K G u b flip p xs h f src out} {τ : Params}
  {x : Data} {sd : Bool} {base g g' : Heap} {east : Bool} {s t v : State}
  {es ys : List Entry} {en : Entry} {events old news : List Event} {item : Event}
  {q : Exact.Query} {j : BandJob} {z : BoundRec}
  {bands : List (SiteBand (oldInner w τ) (edited w τ) (family w τ))}
  {e : EventAt w τ}

open Refine (eventRows event_rows_perm)

def ids (events : List Event) := events.flatMap eventRows

def Chain (g : Heap) : List Event → Prop
  | [] => True
  | a::rest => g.lookup a.slot = some a.row ∧ a.row 2 = .ptr a.query.sep ∧
    a.row 3 = headE rest ∧ Chain g rest

theorem Chain.move (a : Chain g events)
    (keep : ∀ i ∈ ids events, g'.lookup i = g.lookup i) : Chain g' events := by
  induction events with
  | nil => trivial
  | cons e events ih =>
    obtain ⟨row,addr,next_,tail⟩ := a
    exact ⟨(keep _ List.mem_cons_self).trans row,addr,next_,
      ih tail (fun i m => keep _ (.tail _ (.tail _ m)))⟩

theorem Chain.live (a : Chain g events) (mem : item ∈ events) :
    g.lookup item.slot = some item.row ∧ item.row 2 = .ptr item.query.sep := by
  induction events with
  | nil => contradiction
  | cons e events ih =>
    rcases List.mem_cons.mp mem with rfl|m
    · exact ⟨a.1,a.2.1⟩
    exact ih a.2.2.2 m

theorem Chain.log (a : Chain g events) (reg : Region g base (ids events)) :
    Contact.Log g events := by
  have nd := (reg.perm (event_rows_perm events)).unique
  refine ⟨(List.nodup_append.mp nd).1,fun _ m => (a.live m).1,?_,?_⟩
  · intro e m
    exact ⟨_,(a.live m).2,(reg.domain _).mpr (.inl (List.mem_flatMap.mpr
      ⟨e,m,.tail _ List.mem_cons_self⟩))⟩
  rintro pre e rest rfl
  clear reg nd
  induction pre with
  | nil => exact a.2.2.1
  | cons _ _ ih => exact ih a.2.2.2

def token := slot (Emit.source 3)
def nilReg := slot (arg 9)
def Keep (s t : State) := ∀ i, i ≠ Emit.source 3 → saved t i = saved s i

theorem Keep.trans (a : Keep s t) (b : Keep t v) : Keep s v :=
  fun i n => (b i n).trans (a i n)

theorem Keep.nil (a : Keep s t) (nil : s.reg nilReg = .nil) : t.reg nilReg = .nil :=
  (a _ (show arg 9 ≠ Emit.source 3 by decide)).trans nil

def releaseOne : Step R_tp 10 := .seqList [
  .read token 2 (port 1),.read token 3 (port 2),.free (port 1),.free token,.copy (port 2) token]

def release : Machine := repeatWhileNeq token nilReg (port 27) (releaseOne.toRoutine (port 27))

theorem release_runs (reg : Region s.heap base (ids events)) (a : Chain s.heap events)
    (cur : s.reg token = headE events) (nil : s.reg nilReg = .nil) :
    ∃ t, release.Runs s t (20*events.length+1) s.size ∧ t.heap = base ∧
      t.reg token = .nil ∧ Keep s t := by
  induction events generalizing s with
  | nil =>
    have eq : s.heap = base := Region.unique_base
      (show Region s.heap s.heap (ids []) from ⟨by simp [ids],by simp [ids],by simp [ids],fun _ _ r => r⟩) reg
    exact ⟨s,whileNeq_done (cur.trans nil.symm),eq,cur,fun _ _ => rfl⟩
  | cons e events ih =>
    obtain ⟨lk,sep,next_,tail⟩ := a
    change s.reg token = .ptr e.slot at cur
    change Region s.heap base (e.slot :: e.query.sep :: ids events) at reg
    have row := Finmap.mem_of_lookup_eq_some lk
    have addr := (reg.domain _).mpr (.inl (.tail _ List.mem_cons_self))
    have nd := List.nodup_cons.mp reg.unique
    have ne : e.slot ≠ e.query.sep := fun eq => nd.1 (eq ▸ List.mem_cons_self)
    let v : State := ⟨(((s.put (port 1) (.ptr e.query.sep)).put (port 2) (headE events)).put
      token (headE events)).reg,(s.heap.erase e.query.sep).erase e.slot⟩
    have ex : releaseOne.exec s = some v := by
      simp +decide [releaseOne,Step.exec,Step.seqList,Store.put,token,nilReg,cur,lk,sep,next_,
        v,addr,ne,row,Finmap.mem_erase] at *
    have step := (Step.sound _ (port 27) ex).1
    have bank : Keep s v := by
      intro i m
      simp only [reg_saved,v,token,Store.put,Function.update_of_ne (slots_ne
        (show i.val ≠ (Emit.source 3).val from fun eq => m (Fin.ext eq))),Function.update_of_ne (apart _ _)]
    have live := (reg.perm (List.Perm.swap ..)).erase.erase
    have same (i) (m : i ∈ ids events) : v.heap.lookup i = s.heap.lookup i :=
      (Finmap.lookup_erase_ne (show i ≠ e.slot from fun eq => nd.1 (.tail _ (eq ▸ m)))).trans
        (Finmap.lookup_erase_ne (fun eq => (List.nodup_cons.mp nd.2).1 (eq ▸ m)))
    obtain ⟨t,run,rfl',zero,out⟩ := ih (s:=v) live (tail.move same)
      (by simp [v,Store.put]) (bank.nil nil)
    have diff : s.reg token ≠ s.reg nilReg := by rw [cur,nil];simp
    have cap : v.size ≤ s.size := step.output_size
    have cost : releaseOne.cost ≤ 18 := by decide
    exact ⟨_,(whileNeq_step diff step run).mono (by rw [List.length_cons];omega)
      (by rw [show releaseOne.allocs = 0 by decide];omega),rfl',zero,bank.trans out⟩

theorem chain_of_log (log : Contact.Log g events) (look : ∀ i ∈ events, i.row 2 = .ptr i.query.sep)
    (live : ∀ i ∈ events, g'.lookup i.slot = some i.row) : Chain g' events := by
  induction events with
  | nil => trivial
  | cons e events ih =>
    refine ⟨live _ List.mem_cons_self,look _ List.mem_cons_self,log.links [] _ _ rfl,ih
      ⟨(List.nodup_cons.mp log.unique).2,fun _ m => log.live _ (.tail _ m),
       fun _ m => log.dividers _ (.tail _ m),?_⟩
      (fun _ m => look _ (.tail _ m)) (fun _ m => live _ (.tail _ m))⟩
    exact fun pre a rest eq => log.links (e::pre) _ _ (congrArg (List.cons e) eq)

theorem links_move (a : Links g es)
    (same : ∀ i ∈ es.flatMap Entry.ids, g'.lookup i = g.lookup i) : Links g' es := by
  induction es with
  | nil => trivial
  | cons e es ih =>
    exact ⟨(same _ (List.mem_append_left _ (Reverse.Entry.mem e))).trans a.1,
      ih a.2 (fun _ m => same _ (List.mem_append_right _ m))⟩

theorem sheet_move (a : Sheet x sd f g es) {base' : Heap}
    (rg : Region g' base' (es.flatMap Entry.ids))
    (same : ∀ i ∈ es.flatMap Entry.ids, g'.lookup i = g.lookup i) :
    Sheet x sd base' g' es := by
  refine ⟨rg,links_move a.links same,fun e m => Reverse.Entry.live_tail (a.live _ m) ?_⟩
  intro i n
  exact same i (List.mem_flatMap.mpr ⟨e,m,by rw [e.head];exact .tail _ n⟩)


open Refinement
variable {cursor : CursorMem} {a : Enclosed w cursor} {rows : List SiteData} {k : ℕ} {outcome : Mixed.Sweep.WideMem}
  {pass : Pass a g rows τ outcome k} {board : Fin Whole → Word} {d : Arena} {rs : Results w τ}
  {dv : Heap}


theorem discard (dec : Decoded pass board d rs dv es) :
    ∃ t, release.Runs (active d) t (20*pass.events.length+1) d.size ∧
      Sheet w.data (!b) (w.ext ∪ f) t.heap es ∧ t.reg token = .nil ∧
      Keep (active d) t := by
  have tk := dec.tickets
  have rackRows := (Region.of_split tk.log (Emit.event_keys _) tk.unique).compose
    (Region.of_split tk.split tk.keys tk.separate)
  have all := dec.sheet.rows.compose (rackRows.perm (event_rows_perm _).symm)
  obtain ⟨base,reg,tail⟩ := all.move.partition
  have same (i) (m : i ∈ es.flatMap Entry.ids) : base.lookup i = d.heap.lookup i :=
    Refine.projected reg i ((tail.domain i).mpr (.inl m))
  have sh := sheet_move dec.sheet tail same
  have chain : Chain d.heap pass.events := by
    apply chain_of_log pass.log (fun i m => (tk.read _ m).1)
    intro item m
    have mem : item.slot ∈ Emit.eventHeap pass.events := by
      rw [←Finmap.mem_keys,Emit.event_keys,List.mem_toFinset]
      exact List.mem_map_of_mem m
    obtain ⟨r,rd⟩ := Finmap.mem_iff.mp mem
    exact dec.sheet.rows.keep _ _ (tk.log.read (rd.trans
      ((pass.split.read rd).symm.trans (pass.log.live _ m))))
  have top : saved (active d) (Emit.source 3) = headE pass.events := by
    rw [dec.saved_eq,Function.update_of_ne (by decide),pass.head]
  have zero : saved (active d) (arg 9) = .nil := by
    rw [dec.saved_eq,Function.update_of_ne (by decide),pass.empty]
  obtain ⟨t,go,eq,out,bank⟩ := release_runs (s:=active d) reg chain top zero
  exact ⟨t,go,by rw [eq];exact sh,out,bank⟩


end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
