module

public import DCH.Unified.Merger.MergerBands.Search
public import DCH.Unified.Merger.MergerBands.Project
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerBands
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

open SymbolicApply (ApplyRegs)
open SymbolicBridgeSearch (SearchRegs)
open SymbolicCreate (CreateRegs)

namespace Update

abbrev BanksCount := R + Renew.Regs

def renew : Routine BanksCount 10 := Banks.join search Renew.localRoutine (Fin.castAdd _ 8)

def file (a : Fin ApplyRegs → Word) (b : Fin SearchRegs → Word)
    (points marks c : Fin 16 → Word) (d : Fin CreateRegs → Word) (h : Rows 10) : Store BanksCount 10 :=
  Banks.store (Banks.store a b h).reg (Renew.args points marks c d h).reg h

def cost (e : Edit) (r : SearchResult) (w : Renew.Window) :=
  work e r + 1 + (w.size+1)*Renew.localRate

theorem renew_runs {e : Edit} {q : Query} {pool : Finset Point} {w : Renew.Window}
    {s : Store ApplyRegs 10} {b : Fin SearchRegs → Word}
    {points marks c : Fin 16 → Word} {d : Fin CreateRegs → Word} {base : Rows 10}
    (edit : e.Ready pool s) (query : q.Ready pool ⟨b,e.heap s.heap⟩)
    (tapes : Renew.Local points marks c d (e.heap s.heap) w base) :
    ∃ (v : Store R 10) (r : SearchResult) (vtx mrk u : Mem) (t : Renew.Machine) (l k : Rows 10),
      renew.Runs (file s.reg b points marks c d s.heap)
        (Banks.store v.reg (Renew.args vtx.reg mrk.reg u.reg t.reg t.heap).reg t.heap)
        (cost e r w) (s.size+4*w.size) ∧ Found e q s.heap v r ∧ Renew.Installed t w base l k := by
  obtain ⟨v,r,run,found⟩ := search_runs edit query
  rw [← found.heap] at tapes
  obtain ⟨vtx,mrk,u,t,l,k,go,installed⟩ := Renew.localRoutine_runs tapes
  have le : v.size ≤ s.size := run.output_size
  have all := Banks.runs (b:=(Renew.args points marks c d s.heap).reg) (Fin.castAdd (16+(16+CreateRegs)) (8 : Fin 16)) run go
  change (renew.Runs _ _ _ (max s.size (v.size+4*w.size))) at all
  exact ⟨v,r,vtx,mrk,u,t,l,k,all.mono le_rfl (by omega),found,installed⟩

def bill (e : Edit) (r : SearchResult) (w : Renew.Window) (n : ℕ) :=
  cost e r w + 1 + (38*n+12)

def rate (c : ℕ) := SymbolicApply.applyLinearConst * 3 +
  SymbolicBridgeSearch.searchStepClock + SymbolicBridgeSearch.searchInitClock +
  Renew.localRate + 2*(c+3) + 60

theorem paid {I : Inputs} {p : Point} {side : Bool} {L : List Point}
    {e : Edit} {q : Query} {s : Store R 10} {r : SearchResult} {h : Rows 10}
    {old new : Finset Point} (c : ℕ) (w : Renew.Window) (legal : I.Legal)
    (edit : LegalReplace I side p L) (found : Found e q h s r)
    (patch : e.patch.length ≤ L.length+2)
    (keep : BridgeCode.PreservesSelections I (I.replace side p L) old new) :
    let J := I.replace side p L
    let n := (I.report J).length
    bill e r w n + credit J new c ≤ credit I old c +
      rate c * (1 + L.length + n + w.size + r.departures.length) := by
  have balance := replace_credit c legal edit keep
  dsimp only at balance ⊢
  rw [PerturbBridge.hull_report legal edit] at balance
  let N := 1 + L.length + (I.report (I.replace side p L)).length + w.size + r.departures.length
  have a := Nat.mul_le_mul_left SymbolicApply.applyLinearConst
    (show e.patch.length+1 ≤ 3*N by unfold N;omega)
  have b := Nat.mul_le_mul_left SymbolicBridgeSearch.searchStepClock
    (show r.tests ≤ N by unfold N;have := found.tests;omega)
  have g := Nat.mul_le_mul_left SymbolicBridgeSearch.searchInitClock
    (show 1 ≤ N by unfold N;omega)
  have f := Nat.mul_le_mul_right Renew.localRate (show w.size+1 ≤ N by unfold N;omega)
  have i := Nat.mul_le_mul_left (2*(c+3)) (show L.length ≤ N by unfold N;omega)
  rw [Nat.mul_one] at g
  rw [Nat.mul_comm N] at f
  rw [← Nat.mul_assoc] at a
  unfold bill cost work rate
  simp only [Nat.add_mul,Nat.one_mul] at balance f ⊢
  unfold N at a b g f i
  omega

end Update

/-- Caller banks contain the active patch, search cursors, the band finger,
renewal inputs and the report source respectively. -/
def symbolicUpdateStepRoutine (link : Fin 10) : Routine (Update.BanksCount + 16) 10 :=
  Banks.join Update.renew (buildReportPacketRoutine link) 8

open Update

theorem symbolicUpdateStepRoutine_runs {e : Edit} {q : Query} {pool : Finset Point}
    {w : Renew.Window} {s : Store ApplyRegs 10} {b : Fin SearchRegs → Word}
    {points marks c : Fin 16 → Word} {d : Fin CreateRegs → Word} {core frame : Rows 10}
    (edit : e.Ready pool s) (query : q.Ready pool ⟨b,e.heap s.heap⟩)
    (tapes : Renew.Local points marks c d (e.heap s.heap) w (core ∪ frame)) (inside : w.InPool pool)
    {I : Inputs} {p : Point} {side : Bool} {L : List Point}
    (legal : I.Legal) (change : LegalReplace I side p L)
    {dir : Directory} {loc : LocatorTable} {root : ℕ} (report : Fin 16 → Word)
    (ptr : report 9 = .ptr root) (link : Fin 10) (xs : List Cell)
    (sep : core.Disjoint frame) (cur : report 0 = head xs)
    (src : Copy.Source core (.report link) xs) (based : Based dir xs)
    (named : ∀ x ∈ xs, x.addr = loc.locate x.point)
    (order : xs.map Cell.point = PerturbBridge.delta (PerturbBridge.hull I)
      (PerturbBridge.hull (I.replace side p L)))
    {old new : Finset Point} (factor : ℕ) (patch : e.patch.length ≤ L.length+2)
    (keep : BridgeCode.PreservesSelections I (I.replace side p L) old new) :
    let J := I.replace side p L
    let n := (I.report J).length
    ∃ (v : Store R 10) (r : SearchResult) (vtx mrk u : Mem) (t : Renew.Machine)
        (l k : Rows 10) (z : Mem) (out : Rows 10) (ads : List ℕ),
      let owned := l ∪ k ∪ core
      let start := Banks.store (file s.reg b points marks c d s.heap).reg report s.heap
      let stop := Banks.store (Banks.store v.reg (Renew.args vtx.reg mrk.reg u.reg t.reg t.heap).reg t.heap).reg
        z.reg z.heap
      (symbolicUpdateStepRoutine link).Runs start stop (bill e r w n)
        (s.size + 4*w.size + 2*n) ∧ Found e q s.heap v r ∧
      Renew.Installed t w (core ∪ frame) l k ∧
      (∀ᶠ x in levels, Applied e s.heap v.heap x ∧ Update.Contact q r x ∧ w.Sound x) ∧
      z.heap = owned ∪ out ∪ frame ∧ owned.Disjoint frame ∧
      owned.Disjoint out ∧ out.Disjoint frame ∧ out.keys = ads.toFinset ∧ ads.Nodup ∧
      z.reg 9 = .ptr root ∧ ReportPacket10 dir z.heap loc (z.reg 0) (I.report J) ads ∧
      bill e r w n + credit J new factor ≤ credit I old factor +
        rate factor * (1 + L.length + n + w.size + r.departures.length) := by
  obtain ⟨v,r,vtx,mrk,u,t,l,k,run,found,a⟩ := renew_runs edit query tapes
  let y : Mem := ⟨report,t.heap⟩
  have heap : y.heap = l ∪ k ∪ core ∪ frame := by rw [rows_union_assoc];exact a.heap
  obtain ⟨dc,df⟩ := rows_disjoint_union_right.mp a.sep
  have source : Copy.Source y.heap (.report link) xs := by
    apply reportSource_mono src
    intro x m
    have live : x.addr ∈ core := by
      clear order cur named based
      induction xs with
      | nil => contradiction
      | cons z zs ih =>
        obtain ⟨⟨_,rd,_⟩,_,tail⟩ := src
        rcases List.mem_cons.mp m with rfl|m
        · exact Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rd)
        exact ih tail m
    rw [heap,Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr live)),
      Finmap.lookup_union_right (fun z => dc _ z live)]
  obtain ⟨z,out,ads,go,hz,ao,ofr,keys,nd,_,packet,save⟩ :=
    buildReportPacketRoutine_runs y _ _ link heap cur source based named
  rw [PerturbBridge.hull_report legal change] at order
  have len := congrArg List.length order
  rw [List.length_map] at len
  rw [order] at packet
  rw [len] at go
  have size : y.size ≤ s.size + 4*w.size := run.output_size
  have full := Banks.runs (b:=report) 8 run go
  refine ⟨v,r,vtx,mrk,u,t,l,k,z,out,ads,full.mono le_rfl (by omega),found,a,?_,hz,
    rows_disjoint_union_left.mpr ⟨df,sep⟩,ao,ofr,keys,nd,
    (save 9 (by decide)).trans ptr,packet,paid factor w legal change found patch keep⟩
  filter_upwards [found.geometry,Renew.Window.sound inside] with x h hw
  exact ⟨h.1,h.2,hw⟩

end DCH.Unified.Merger.MergerBands
