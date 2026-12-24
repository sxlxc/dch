module

public import DCH.Merger.Machine.SharedPartnerCall
public import DCH.Merger.Machine.ExclusiveRemoval
public import DCH.Merger.Machine.RemovalPrimary
import Mathlib.Tactic

/-! Stage a two-source replacement from its linked geometric contact rows.
The same registrar handles shared and new coordinates. The source splice
and retirement retain an opposite occurrence of the old pivot when present. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.ContactPartners
open PointerMachine FingerTree.Code SourceSplice BridgeCode Alignment Creation Register Overlay TwoSource
open scoped Classical

def sourceRemoval (d finish : Bool) : Routine 10 9 :=
  let f := if finish then exclusivePrefix d else (Discovery.disjointProgram d).seq (spliceF d)
  ⟨_,f.first,f.code⟩

def removePass (d finish : Bool) : Routine R F := .seq 5 pass ((sourceRemoval d finish).bank 182)

theorem remove_pass {base : Memory} (s : Mem) (finish : Bool) {I dir l r A B es d p L xs pkt}
    (data : Native.OpenInput base (low s) xs pkt I dir l r A B es d p L)
    (legal : LegalReplace I d p (xs.map Cell.point)) (gone : p∉xs.map Cell.point)
    (privacy : ∀q∈xs,q.base∉[dir,l,r]) (blank : ∀q∈xs,read s.heap q.addr 5=some .nil)
    (rs : List Record) (v : SpliceView) {lo hi} (bd : Borders s v lo hi) (recs : Records s.heap rs)
    (entry : s.reg 26=nextAt (rs.map Prod.fst) .nil) (zero : s.reg 19=.scalar 0)
    {T U V : Finset Point} {H K : Finset Shortcut} (valid : v.Valid T U) (fresh : xs.map Cell.point=v.fresh)
    (sc : ∀k∈H,k.Local (upperClosure V) (upperClosure U)) (oc : ∀k∈K,k.Local (upperClosure U) (upperClosure V))
    (src : List Cell) (asc : src.map Cell.point=UpperChain U) (bsc : (cells (!d) A B).map Cell.point=UpperChain V)
    (real : LocalRows v (rs.map Prod.snd) U V H K src (cells (!d) A B))
    (sub : ∀q∈xs,q∈src) (nd : (src.map Cell.addr).Nodup) :
    let other := oldAt I es (cells (!d) A B)
    ∃ w marked reg joined retired pre old post ids, (removePass d finish).Runs s w
        (perRow*rs.length+flag.cost+2+1+(29*xs.length+60)) (s.size+newCount other xs) ∧
      low w=(if finish then retired else joined) ∧ old.point=p ∧ Patch s.heap marked.heap (xs.map Cell.addr) ∧
      ∃ st : Transition d base marked reg joined retired I dir l r A B es pre old post xs ids pkt,
        Staged retired st.model.next dir l r st.model.A' st.model.B' st.model.loc I.visible := by
  obtain rfl := data.source.symm
  obtain ⟨t,markRun,patch,keys,marks,keep⟩ := mark_packet s xs (cells (!d) A B) blank rs v bd recs entry zero
    valid fresh sc oc src asc bsc real sub nd
  let other := oldAt I es (cells (!d) A B)
  let data' : Native.OpenInput base (low t) xs pkt I dir l r A B es d p (xs.map Cell.point) :=
    ⟨data.ready,rfl,data.bases,patch.chain data.chain,patch_extends patch data.ext data.fresh,data.fresh,
      (keep _ (by decide)).trans data.arg,(keep _ (by decide)).trans data.head,(keep _ (by decide)).trans data.root⟩
  obtain ⟨reg,ids,first,out⟩ := Discovery.register_marked data'.ready d p xs legal gone data'.ext data'.fresh
    marks data'.chain data'.arg data'.head data'.root
  obtain ⟨n,j,old,pre,post,run,early,rem⟩ := prepare_from_both data' legal gone _ (directGrowth d) _ first out
  have ctx : RemovalModel.Context d base (low t) reg I dir l r A B es pre old post xs ids pkt := by
    obtain rfl := rem.point;exact ⟨data',rem.split,legal,gone,rem.registered.output⟩
  have st : Transition d base (low t) reg j n I dir l r A B es pre old post xs ids pkt := by
    obtain rfl := rem.point;exact ⟨ctx,rem.spliced,rem.heap,rem.root,rem.clear⟩
  let result := if finish then n else j
  let w := (⟨result.regs,result.heap⟩ : Store 10 9).extend (t.extra (R:=10) (K:=182))
  have narrow : (sourceRemoval d finish).Runs (t.base (R:=10) (K:=182)) ⟨result.regs,result.heap⟩
      (29*xs.length+60) (t.size+newCount other xs) := by
    cases finish
    · let f := (Discovery.disjointProgram d).seq (spliceF d)
      exact ⟨f.last,f.halt,early.weaken (by omega) le_rfl⟩
    · exact ⟨(exclusivePrefix d).last,(exclusivePrefix d).halt,run.weaken (by omega) le_rfl⟩
  have wide : ((sourceRemoval d finish).bank 182).Runs t w (29*xs.length+60) (t.size+newCount other xs) := by
    simpa only [Store.extend_base] using (sourceRemoval d finish).bank_runs (t.extra (R:=10) (K:=182)) narrow
  have size : t.size=s.size := congrArg Finset.card keys
  have output : low w=result := by
    change (⟨((⟨result.regs,result.heap⟩ : Store 10 9).extend _).base.reg,result.heap⟩ : Memory)=result
    rw [Store.base_extend]
  exact ⟨w,low t,reg,j,n,pre,old,post,ids,(Routine.seq_runs 5 markRun wide).mono le_rfl (by rw [size];simp [other]),
    output,rem.point,patch,st,st.staged privacy⟩

end DCH.Merger.Physical.SharedHandle.ContactPartners
