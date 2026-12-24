module

public import DCH.Merger.Machine.SharedPartnerPorts
import Mathlib.Tactic

/-! Execute the mixed-source splice with the paper controller's live ABI.
The old pivot stays allocated until the pending equality tests finish.
Other coordinates in the packet may already have an opposite owner. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice BridgeCode SharedHandle Alignment Creation Register Overlay TwoSource ContactPartners
open scoped Classical

def callSharedSource (d : Bool) : Routine R F := .seq 5 classify (callSource d)

private theorem ports_after {s t u : Mem} {l r} (p : Ports t u l r)
    (frame : ∀i∈callerPorts,t.reg i=s.reg i) : Ports s u l r :=
  ⟨⟨p.guards.1.trans (frame _ (by decide)),p.guards.2.1.trans (frame _ (by decide)),
    p.guards.2.2.1.trans (frame _ (by decide)),p.guards.2.2.2.trans (frame _ (by decide))⟩,
    p.roots,p.returnPort,⟨p.lost.1.trans (frame _ (by decide)),p.lost.2.trans (frame _ (by decide))⟩,
    fun g f => (p.banks g f).trans (frame _ (by cases g <;> cases f <;> decide)),
    p.packet.trans (frame _ (by decide)),p.oldRoom.trans (frame _ (by decide)),
    fun g => (p.oldSlots g).trans (frame _ (by cases g <;> decide))⟩

theorem shared_from {base : Memory} (s : Mem) {I dir l r A B es d p L xs pkt z}
    (data : Native.OpenInput base (Narrow (beforeCall s (locate es p) dir)) xs pkt I dir l r A B es d p L)
    (legal : LegalReplace I d p (xs.map Cell.point)) (gone : p∉xs.map Cell.point) (away : p∉I.side (!d))
    (privacy : ∀q∈xs,q.base∉[dir,l,r])
    (pivot : s.reg 0=.ptr z) (back : read base.heap z 2=some (.ptr (locate es p)))
    (parent : read base.heap (locate es p) 8=some (.ptr dir))
    {markRoutine : Routine R F} {time : ℕ} {u : Mem} (inspect : markRoutine.Runs s u time s.size)
    (patch : Patch s.heap u.heap (xs.map Cell.addr)) (keys : u.heap.keys=s.heap.keys)
    (marks : ∀q∈xs,read u.heap q.addr 5=some (ptr ((Partners.partner q.point (cells (!d) A B)).map Cell.addr)))
    (frame : ∀i∈callerPorts,u.reg i=s.reg i) :
    let other := oldAt I es (cells (!d) A B)
    ∃ t marked registered joined retired pre old post ids, (Routine.seq 5 markRoutine (callSource d)).Runs s t
        (time+1+sourceTime xs.length) (s.size+newCount other xs) ∧
      t.heap=joined.heap ∧ Extends retired.heap t.heap ∧ t.reg 0=.ptr (locate es p) ∧ Ports s t l r ∧ old.point=p ∧ Patch s.heap marked.heap (xs.map Cell.addr) ∧
      ∃ st : Transition d base marked registered joined retired I dir l r A B es pre old post xs ids pkt,
        Staged ⟨retired.regs,t.heap⟩ st.model.next dir l r st.model.A' st.model.B' st.model.loc I.visible := by
  obtain rfl := data.source.symm
  let b := Narrow (beforeCall u (locate es p) dir)
  have ex : Extends base.heap u.heap := patch_extends patch data.ext data.fresh
  let data' : Native.OpenInput base b xs pkt I dir l r A B es d p (xs.map Cell.point) :=
    ⟨data.ready,rfl,data.bases,patch.chain data.chain,ex,data.fresh,rfl,(frame 29 (by decide)).trans data.head,rfl⟩
  obtain ⟨reg,ids,first,out⟩ := Discovery.register_marked data'.ready d p xs legal gone ex data.fresh
    marks data'.chain data'.arg data'.head data'.root
  obtain ⟨n,j,old,pre,post,_,early,rem⟩ := prepare_from_both data' legal gone _ (directGrowth d) _ first out
  have early' := early.weaken (n:=29*xs.length+60) (by omega) le_rfl
  obtain ⟨t,run,heap,ext,arg,ports⟩ := source_from u data' legal gone away early' rem
    ((frame 0 (by decide)).trans pivot) (Extends.read ex back) (Extends.read ex parent)
  have ctx : RemovalModel.Context d base b reg I dir l r A B es pre old post xs ids pkt := by
    obtain rfl := rem.point;exact ⟨data',rem.split,legal,gone,rem.registered.output⟩
  have st : Transition d base b reg j n I dir l r A B es pre old post xs ids pkt := by
    obtain rfl := rem.point;exact ⟨ctx,rem.spliced,rem.heap,rem.root,rem.clear⟩
  have size : u.size=s.size := congrArg Finset.card keys
  exact ⟨t,b,reg,j,n,pre,old,post,ids,(Routine.seq_runs 5 inspect run).mono le_rfl (by rw [size];simp),
    heap,ext,arg,ports_after ports frame,rem.point,patch,st,(st.staged privacy).extends ext⟩

theorem shared_source_runs {base : Memory} (s : Mem) {I dir l r A B es d p L xs pkt z}
    (data : Native.OpenInput base (Narrow (beforeCall s (locate es p) dir)) xs pkt I dir l r A B es d p L)
    (legal : LegalReplace I d p (xs.map Cell.point)) (gone : p∉xs.map Cell.point) (away : p∉I.side (!d))
    (blank : ∀q∈xs,read s.heap q.addr 5=some .nil) (privacy : ∀q∈xs,q.base∉[dir,l,r])
    (pivot : s.reg 0=.ptr z) (back : read base.heap z 2=some (.ptr (locate es p)))
    (parent : read base.heap (locate es p) 8=some (.ptr dir))
    (rs : List ContactPartners.Record) (v : SpliceView) {lo hi} (bd : Borders (entered s) v lo hi)
    (recs : Records s.heap rs) (stream : s.reg 170=nextAt (rs.map Prod.fst) .nil)
    {T U V : Finset Point} {H K : Finset Shortcut} (valid : v.Valid T U) (fresh : xs.map Cell.point=v.fresh)
    (sc : ∀k∈H,k.Local (upperClosure V) (upperClosure U)) (oc : ∀k∈K,k.Local (upperClosure U) (upperClosure V))
    (src : List Cell) (asc : src.map Cell.point=UpperChain U) (bsc : (cells (!d) A B).map Cell.point=UpperChain V)
    (real : LocalRows v (rs.map Prod.snd) U V H K src (cells (!d) A B))
    (sub : ∀q∈xs,q∈src) (nd : (src.map Cell.addr).Nodup) :
    let other := oldAt I es (cells (!d) A B)
    ∃ t marked registered joined retired pre old post ids, (callSharedSource d).Runs s t
        (classifyTime rs.length+1+sourceTime xs.length) (s.size+newCount other xs) ∧
      t.heap=joined.heap ∧ Extends retired.heap t.heap ∧ t.reg 0=.ptr (locate es p) ∧ Ports s t l r ∧ old.point=p ∧ Patch s.heap marked.heap (xs.map Cell.addr) ∧
      ∃ st : Transition d base marked registered joined retired I dir l r A B es pre old post xs ids pkt,
        Staged ⟨retired.regs,t.heap⟩ st.model.next dir l r st.model.A' st.model.B' st.model.loc I.visible := by
  obtain ⟨u,inspect,patch,keys,marks,frame⟩ := classify_packet s xs (cells (!d) A B) blank rs v bd recs stream
    valid fresh sc oc src asc bsc real sub nd
  exact shared_from s data legal gone away privacy pivot back parent inspect patch keys marks frame

end DCH.Merger.Physical.PaperReplace
