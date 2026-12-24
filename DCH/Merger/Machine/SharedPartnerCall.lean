module

public import DCH.Merger.Machine.SharedPartnerPass
public import DCH.Machine.RegisterBank
import Mathlib.Tactic

/-! Combine the certificate-row pass with the same native registrar that
implements exclusive removal. Shared packet vertices reuse their opposite
source's public locator. Only new public locators contribute to the peak. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.ContactPartners
open PointerMachine FingerTree.Code SourceSplice BridgeCode Alignment Creation Register Overlay
open scoped Classical

theorem markAll_patch (h : Storage) (pairs : List (Cell×Cell)) (xs : List Cell) (targets : ∀z∈pairs,z.1∈xs) :
    Patch h (markAll h pairs) (xs.map Cell.addr) := by
  refine ⟨fun i f w nf rd => (markAll_frame _ _ _ _ (.inl (by rcases nf with rfl|rfl <;> decide))).trans rd,
    fun i w rd => (markAll_frame _ _ _ _ (.inl (by decide))).trans rd,?_⟩
  intro i f w off rd
  exact (markAll_frame h pairs i f (.inr (fun z m eq => off (eq ▸ List.mem_map_of_mem (f:=Cell.addr) (targets z m))))).trans rd

theorem patch_lookup {h k : Storage} {as : List ℕ} (frame : Patch h k as)
    {i row} (off : i∉as) (lk : h.lookup i=some row) : k.lookup i=some row := by
  have keep (f : Fin 9) : read k i f=some (row f) :=
    frame.outside _ _ _ off (by simp [FingerTree.Code.read,lk])
  obtain ⟨out,rd,_⟩ := fetch (keep 0)
  have identify : out=row := funext fun f => by simpa [FingerTree.Code.read,rd] using keep f
  exact identify ▸ rd
theorem patch_extends {before h k : Storage} {as : List ℕ} (frame : Patch h k as) (orig : Extends before h)
    (fresh : ∀i∈as,i∉before.keys) : Extends before k := by
  intro i row lk
  have off : i∉as := fun m => fresh i m (Finmap.mem_of_lookup_eq_some lk)
  exact patch_lookup frame off (orig _ _ lk)

abbrev low (s : Mem) : Memory := ⟨(s.base (R:=10) (K:=182)).reg,s.heap⟩

def registrar (d : Bool) : Routine 10 9 :=
  ⟨_,(Discovery.disjointProgram d).first,(Discovery.disjointProgram d).code⟩

def registerPass (d : Bool) : Routine R F := .seq 5 pass ((registrar d).bank 182)

theorem mark_packet (s : Mem) (xs other : List Cell) (blank : ∀q∈xs,read s.heap q.addr 5=some .nil)
    (rs : List Record) (v : SpliceView) {lo hi} (bd : Borders s v lo hi) (recs : Records s.heap rs)
    (entry : s.reg 26=nextAt (rs.map Prod.fst) .nil) (zero : s.reg 19=.scalar 0)
    {T U V : Finset Point} {H K : Finset Shortcut} (valid : v.Valid T U) (fresh : xs.map Cell.point=v.fresh)
    (sc : ∀k∈H,k.Local (upperClosure V) (upperClosure U)) (oc : ∀k∈K,k.Local (upperClosure U) (upperClosure V))
    (src : List Cell) (asc : src.map Cell.point=UpperChain U) (bsc : other.map Cell.point=UpperChain V)
    (real : LocalRows v (rs.map Prod.snd) U V H K src other)
    (sub : ∀q∈xs,q∈src) (nd : (src.map Cell.addr).Nodup) :
    ∃ t,pass.Runs s t (perRow*rs.length+flag.cost+2) s.size ∧
      Patch s.heap t.heap (xs.map Cell.addr) ∧ t.heap.keys=s.heap.keys ∧
      (∀q∈xs,read t.heap q.addr 5=some (ptr ((Partners.partner q.point other).map Cell.addr))) ∧
      ∀i,preserved i → t.reg i=s.reg i := by
  let js := jobs v (rs.map Prod.snd)
  have samePoints : (src.map Cell.point).Nodup := asc ▸ (upperChain_increasing U).imp (fun lt eq => lt.ne (congrArg Prod.fst eq))
  have targets (ab : Cell×Cell) (m : ab∈js) : ab.1∈xs := by
    obtain ⟨sr,_,fm,_⟩ := (jobs_exact valid sc oc asc bsc real ab.1 ab.2).mp m
    obtain ⟨x,xm,at_⟩ := List.mem_map.mp (fresh.symm ▸ fm)
    have eq := (List.nodup_map_iff_inj_on samePoints.of_map).mp samePoints x (sub x xm) _ sr at_
    exact eq ▸ xm
  obtain ⟨t,marks,th,keep⟩ := pass_runs s rs bd recs entry zero
  have patch : Patch s.heap t.heap (xs.map Cell.addr) := th ▸ markAll_patch s.heap js xs targets
  have keys : t.heap.keys=s.heap.keys := th ▸ markAll_keys _ _
  have marked_ := marked valid sc oc asc bsc real s.heap xs fresh sub nd blank
  exact ⟨t,marks,patch,keys,fun q h => th ▸ marked_ q h,keep⟩

theorem register_pass {base : Memory} (s : Mem) {I dir l r A B es} (ready : Ready base I dir l r A B es)
    (d : Bool) (p : Point) (xs : List Cell) (edit : LegalReplace I d p (xs.map Cell.point)) (gone : p∉xs.map Cell.point)
    (warm : Extends base.heap s.heap) (new_ : ∀i∈xs.map Cell.addr,i∉base.heap.keys)
    (blank : ∀q∈xs,read s.heap q.addr 5=some .nil) (packet : Chain s.heap 1 xs)
    (arg : s.reg 0=.ptr (locate es p)) (head_ : s.reg 1=Physical.head xs) (root : s.reg 9=.ptr dir)
    (rs : List Record) (v : SpliceView) {lo hi} (bd : Borders s v lo hi) (recs : Records s.heap rs)
    (entry : s.reg 26=nextAt (rs.map Prod.fst) .nil) (zero : s.reg 19=.scalar 0)
    {T U V : Finset Point} {H K : Finset Shortcut} (valid : v.Valid T U) (fresh : xs.map Cell.point=v.fresh)
    (sc : ∀k∈H,k.Local (upperClosure V) (upperClosure U)) (oc : ∀k∈K,k.Local (upperClosure U) (upperClosure V))
    (src : List Cell) (asc : src.map Cell.point=UpperChain U) (bsc : (cells (!d) A B).map Cell.point=UpperChain V)
    (real : LocalRows v (rs.map Prod.snd) U V H K src (cells (!d) A B))
    (sub : ∀q∈xs,q∈src) (nd : (src.map Cell.addr).Nodup) :
    let other := oldAt I es (cells (!d) A B)
    ∃ u ids,(registerPass d).Runs s u (perRow*rs.length+flag.cost+2+1+(22*xs.length+13))
      (s.size+newCount other xs) ∧ Discovery.Registered (low s) (low u) d dir (locate es p) xs other ids := by
  obtain ⟨t,marks,patch,keys,marked_,keep⟩ := mark_packet s xs (cells (!d) A B) blank rs v bd recs entry zero
    valid fresh sc oc src asc bsc real sub nd
  let other := oldAt I es (cells (!d) A B)
  obtain ⟨n,ids,calls,done_⟩ := Discovery.register_marked ready d p xs edit gone (patch_extends patch warm new_) new_
    marked_ (patch.chain packet)
    (show (low t).regs 0=.ptr (locate es p) from (keep _ (by decide)).trans arg)
    (show (low t).regs 1=Physical.head xs from (keep _ (by decide)).trans head_)
    (show (low t).regs 9=.ptr dir from (keep _ (by decide)).trans root)
  let u := (⟨n.regs,n.heap⟩ : Store 10 9).extend (t.extra (R:=10) (K:=182))
  have small : (registrar d).Runs (t.base (R:=10) (K:=182)) ⟨n.regs,n.heap⟩ (22*xs.length+13) (t.size+newCount other xs) :=
    ⟨(Discovery.disjointProgram d).last,(Discovery.disjointProgram d).halt,calls⟩
  have wide : ((registrar d).bank 182).Runs t u (22*xs.length+13) (t.size+newCount other xs) := by
    simpa only [Store.extend_base] using (registrar d).bank_runs (t.extra (R:=10) (K:=182)) small
  have size : t.size=s.size := congrArg Finset.card keys
  have regs : low u=n := by
    change (⟨((⟨n.regs,n.heap⟩ : Store 10 9).extend _).base.reg,n.heap⟩ : Memory)=n
    rw [Store.base_extend]
  refine ⟨u,ids,(Routine.seq_runs 5 marks wide).mono le_rfl (by rw [size];simp [other]),?_⟩
  rw [regs]
  refine ⟨done_.rows,done_.shared,done_.unique,fun q h eq => keys ▸ done_.fresh q h eq,?_,
    done_.size.trans (by rw [show (low t).heap.keys=s.heap.keys from keys]),
    done_.handleArg,done_.packetArg,done_.directory,?_,?_⟩
  · have both := patch.trans done_.patch
    refine ⟨both.payload,both.previous,fun i f w notIn rd => both.outside i f w ?_ rd⟩
    simp only [List.mem_append,not_or] at notIn ⊢
    exact ⟨notIn.1.2,notIn⟩
  · intro i f w old_ dis sep rd;exact done_.fields i f w old_ dis sep (patch.outside i f w old_ rd)
  · intro i f w free header side_ backlink rd
    exact done_.auxiliary i f w free header side_ backlink (patch.outside i f w free rd)

end DCH.Merger.Physical.SharedHandle.ContactPartners
