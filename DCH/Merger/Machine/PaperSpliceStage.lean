module

public import DCH.Merger.Machine.PaperSpliceCall
public import DCH.Merger.Machine.RemovalCover
import Mathlib.Tactic

/-! Connect the public guards, lost equality reads and bridge capture to
physical source removal. At the return boundary every surviving pre-edit
handle keeps its field values and the captured bypass rows remain usable. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation SharedHandle.Register
open BridgeCode TwoSource
open Publish (Allocated)
open scoped Classical

private theorem links_extend {h k : Storage} (ex : Extends h k) {f xs w} (links : Links h f xs w) : Links k f xs w := by
  induction xs with
  | nil => trivial
  | cons i xs ih => exact ⟨Extends.read ex links.1,ih links.2⟩

theorem atlas_extend {h k xs I loc room} {A : Capture.Atlas I xs} (ex : Extends h k) (old : A.Stored h loc room) :
    A.Stored k loc room := by
  refine ⟨?_,fun g c m => Extends.read ex (old.backlink g c m)⟩
  intro g c m
  have u := old.slots g c m
  refine ⟨Extends.read ex u.first,Extends.read ex u.second,fun z hz => Extends.read ex (u.empty z hz),?_⟩
  intro z x eq;have rd := u.used z x eq
  exact ⟨Extends.read ex rd.edit,Extends.read ex rd.keep,Extends.read ex rd.target⟩

private theorem copyDirectory {h k : Storage} {arcs} (d : BridgeCode.Directory h arcs)
    (same : ∀a∈arcs,∀f w,read h a.row f=some w → read k a.row f=some w)
    (payload : ∀a∈arcs,HasPayload k a.destination) : BridgeCode.Directory k arcs := by
  induction d with
  | nil => exact .nil
  | cons a as src dst next _ _ ih =>
    exact .cons _ _ (same a List.mem_cons_self _ _ src) (same a List.mem_cons_self _ _ dst)
      (same a List.mem_cons_self _ _ next) (payload a List.mem_cons_self)
      (ih (fun e m => same e (.tail _ m)) (fun e m => payload e (.tail _ m)))

/-- Transport a bounded physical bypass directory using its retained rows
and the live destinations in the newly spliced thread. -/
theorem savedRows_after {s t : Mem} {side : Bool} {cs : List Cell} {bank : List BridgeCode.Saved}
    (b : SavedRows s side cs bank)
    (kept : ∀e∈bank,∀row,s.heap.lookup e.row=some row → t.heap.lookup e.row=some row)
    (payload : ∀ c∈cs,HasPayload t.heap c) (ports : ∀f,t.reg (headReg side f)=s.reg (headReg side f)) :
    SavedRows t side cs bank := by
  refine ⟨b.fits,b.live,b.sep,?_,fun f => (ports f).trans (b.heads f)⟩
  intro f
  have source {a : BridgeCode.Arc} (h : a∈savedArcs bank f) : ∃ e∈bank,a=e.arc := by
    obtain ⟨e,em,rfl⟩ := List.mem_map.mp h
    exact ⟨e,(List.mem_filter.mp em).1,rfl⟩
  apply copyDirectory (b.rows f)
  · intro a am j val rd
    obtain ⟨e,me,rfl⟩ := source am
    obtain ⟨r,lk,field⟩ := fetch rd
    change read t.heap e.row j=some val
    rw [FingerTree.Code.read,kept e me r lk];exact congrArg some field
  · intro a am;obtain ⟨e,me,rfl⟩ := source am;exact payload _ (b.live e me).2

theorem locate_split {A B : List Cell} {d p} (ord : Increasing (cells d A B))
    (g : Guards (cells d A B) vis p) {pre old post}
    (other : cells d A B=pre++old::post) (pt : old.point=p) : g.before=pre ∧ g.old=old ∧ g.after_=post := by
  rw [g.source] at ord
  have same : g.old.point=old.point := g.point.trans pt.symm
  have s := List.pairwise_append.mp ord
  have first : old∉g.before := fun mem => (s.2.2 old mem g.old List.mem_cons_self).ne (congrArg Prod.fst same.symm)
  have last : old∉g.after_ := fun mem => ((List.pairwise_cons.mp s.2.1).1 _ mem).ne (congrArg Prod.fst same)
  exact (List.append_cons_inj_of_notMem first last).mp (g.source.symm.trans other)

structure PacketView (base : Memory) (s : Mem) (I : Inputs) (dir l r : ℕ) (A B : List Cell) (es : List Item)
    (p : Point) (L : List Point) (xs : List Cell) (pkt : List (Point×ℕ)) : Prop where
  ready : Ready base I dir l r A B es
  points : xs.map Cell.point=L
  bases : xs.map (fun q => (q.point,q.base))=pkt
  chain : Chain s.heap 1 xs
  ext : Extends base.heap s.heap
  fresh : ∀i∈xs.map Cell.addr,i∉base.heap.keys
  blank : ∀q∈xs,read s.heap q.addr 5=some .nil
  privateBases : ∀q∈xs,q.base∉[dir,l,r]
  pivot : s.reg 0=.ptr (locate es p)
  packet : s.reg 1=head xs

/-- Exact postcondition supplied to the certificate phases and to the final
guarded report. The old chain, the temporary bypasses, and the new source
state all denote records of this single run. -/
structure SplicePost (before : Storage) (t : Mem) (I : Inputs) (d : Bool) (p : Point) (L : List Point)
    (dir l r : ℕ) (A B : List Cell) (es : List Item) (xs : List Cell)
    (slots : Bool→Point→Bool→Option ℕ) where
  guards : Guards (cells d A B) I.visible p
  view : SpliceView
  old : view.old=p
  fresh : view.fresh=L
  valid : view.Valid (I.side d).toFinset ((I.replace d p L).side d).toFinset
  seeds : SeedPacket (I.side d).toFinset (I.side (!d)).toFinset view.old
  bank : Bool→List BridgeCode.Saved
  loc : Point→ℕ
  ports : t.reg 1=BridgeCode.name (guards.left.map loc).getLast? ∧ t.reg 3=BridgeCode.name (guards.right.map loc).head? ∧
    t.reg 7=word guards.before.getLast? ∧ t.reg 8=word guards.after_.head? ∧
    t.reg 50=BridgeCode.name (slots d p false) ∧ t.reg 51=BridgeCode.name (slots d p true) ∧
    t.reg 16=.ptr l ∧ t.reg 17=.ptr r ∧ t.reg 19=.scalar 0 ∧ t.reg 5=.nil ∧ t.reg 2=.nil
  rows : ∀g,SavedRows t g (Capture.patched (fun g => cells g A B) d guards.before xs guards.after_ g) (bank g)
  pairs : ∀g,savedPairs (bank g)=seeds.pairs view d g
  stable : ∀q∈I.visible,loc q=locate es q
  staged : ∃m : Memory,t.heap=m.heap ∧ Staged m (I.replace d p L) dir l r
    (Capture.patched (fun g => cells g A B) d guards.before xs guards.after_ false)
    (Capture.patched (fun g => cells g A B) d guards.before xs guards.after_ true) loc I.visible
  reclaimed : ∃m : Memory,m.heap=((t.heap.erase guards.old.addr).erase guards.old.base).erase (loc p) ∧
    Staged m (I.replace d p L) dir l r
      (Capture.patched (fun g => cells g A B) d guards.before xs guards.after_ false)
      (Capture.patched (fun g => cells g A B) d guards.before xs guards.after_ true) loc I.visible
  fields : ∀q∈guards.left++guards.right,∀f : Fin 9,read t.heap (loc q) f=read before (loc q) f
  privateRows : ∀i∉footprint dir l r A B es,∀f w,read before i f=some w → read t.heap i f=some w
  navigation : ∀c∈guards.before++guards.after_,∀ f : Fin 9,f=6 ∨ f=7 → ∀w,read before c.addr f=some w → read t.heap c.addr f=some w
  neighbors : ∀right,(Capture.nearAt guards.before guards.after_ right).map Cell.point=Capture.chosen view right
  packetHead : t.reg 29=head xs
  packetPoints : xs.map Cell.point=L
  oldRoom : ∃ i, read before (locate es p) 7=some (.ptr i) ∧ t.reg 49=.ptr i
  bypasses : (Capture.bankIds bank).Nodup ∧ (Capture.bankIds bank).length≤4 ∧ ∀i∈Capture.bankIds bank,i∉before.keys
  oldPublic : ∀q∈I.visible,∃ b,HasPayload t.heap ⟨loc q,b,q⟩
  retiring : t.reg 0=.ptr (loc p) ∧ read t.heap (loc p) (SharedHandle.side d)=some (.ptr guards.old.addr) ∧ HasPayload t.heap guards.old
  captured : ∀ (rooms : Bool→ℕ) (raw : Bool→Option Capture.Data),Capture.Slots before (locate es p) rooms raw →
    ∀g,t.reg (Capture.reg g)=Capture.slot (Capture.descriptor (raw g) (rooms g))
  allHandles : ∀q∈(A++B).map Cell.point,loc q=locate es q ∧ ∀f : Fin 9,read t.heap (loc q) f=read before (locate es q) f
  freshHandles : ∀c∈xs,loc c.point∉before.keys ∧ loc c.point∉Capture.bankIds bank
  packetOutsideBank : ∀c∈xs,∀i∈Capture.bankIds bank,c.addr≠i ∧ c.base≠i
  packetFresh : ∀c∈xs,c.addr∉before.keys
  freshLinks : ∀c∈xs,∀f : Fin 9,f∈[1,5,6,7] → read t.heap (loc c.point) f=some .nil
  detached : read t.heap guards.old.addr 8=some (word guards.before.getLast?) ∧
    read t.heap guards.old.addr 1=some (word guards.after_.head?)
  retainedHandles : ∀q∈(A++B).map Cell.point,q≠p → loc q=locate es q ∧
    ∀f : Fin 9,read t.heap (loc q) f=read before (locate es q) f
  master : ∀w,read before dir 0=some w → read t.heap dir 0=some w
  retainedNavigation : ∀c∈A++B,c.point≠p → ∀f : Fin 9,f=6 ∨ f=7 → ∀w,
    read before c.addr f=some w → read t.heap c.addr f=some w
  /-- Old incidence descriptors can still route through a detached shell
  until the archive sweep has cleared them. -/
  oldSources : ∀c∈A++B,HasPayload t.heap c ∧ read t.heap c.addr 2=some (.ptr (loc c.point))

private theorem detached_neighbors {m n : Memory} {d root a old pre post xs}
    (st : Spliced m n d root a old pre post xs) (src : Thread m.heap root (pre++old::post))
    (apart : (xs.map Cell.addr).Disjoint (root::(pre++old::post).map Cell.addr)) :
    read n.heap old.addr 8=some (word pre.getLast?) ∧ read n.heap old.addr 1=some (word post.head?) := by
  have uniq := src.unique
  simp only [List.map_append,List.map_cons,List.nodup_cons,List.nodup_append] at uniq
  have fresh : old.addr∉xs.map Cell.addr := fun h => apart h (by simp)
  have hdr : old.addr≠root := fun eq => uniq.1 (by simp [←eq])
  have outside : old.addr∉localAddrs root pre post xs := by
    intro hit
    simp only [localAddrs,List.map_append,List.mem_cons,List.mem_append] at hit
    rcases hit with eq|((l|r)|f)
    · exact hdr eq
    · exact uniq.2.2.2 _ l _ List.mem_cons_self rfl
    · exact uniq.2.2.1.1 r
    · exact fresh f
  obtain ⟨prev,next⟩ := src.neighbors
  rw [st.field _ 8 (.inl outside) (.inl fresh) (.inl hdr),st.field _ 1 (.inl outside) (.inl fresh) (.inl hdr)]
  simpa [ptr,lastAddr,headAddr,word,Function.comp_def] using And.intro prev next

theorem PacketView.base_indexes {base s I dir l r A B es p L xs pkt}
    (data : PacketView base s I dir l r A B es p L xs pkt)
    (shown : Doubly base.heap (I.visible.map (locate es))) :
    (∀g,Thread s.heap (headers l r g) (cells g A B)) ∧
      SourceLinks s.heap I (locate es) (fun g => cells g A B) ∧ Doubly s.heap (I.visible.map (locate es)) := by
  have th (g : Bool) : Thread s.heap (headers l r g) (cells g A B) := by
    apply thread_patch (Retained.extend_patch data.ext)
    cases g <;> first | exact data.ready.roots.leftSource | exact data.ready.roots.rightSource
  have src0 := sources_of_ready data.ready
  have src : SourceLinks s.heap I (locate es) (fun g => cells g A B) :=
    ⟨src0.points,fun g q h => Extends.read data.ext (src0.owner g q h),fun g l q r cut =>
      ⟨Extends.read data.ext (src0.adjacent g l q r cut).1,Extends.read data.ext (src0.adjacent g l q r cut).2⟩⟩
  exact ⟨th,src,links_extend data.ext shown.forward,links_extend data.ext shown.backward⟩

theorem splice_runs {base s I dir l r A B es d p L xs pkt} (data : PacketView base s I dir l r A B es p L xs pkt)
    (legal : LegalReplace I d p L) (gone : p∉(I.replace d p L).points)
    (ex : exclusive I) (ex' : exclusive (I.replace d p L))
    (shown : Doubly base.heap (I.visible.map (locate es))) (atlas : Capture.Atlas I (fun g => cells g A B))
    (room : Point→Bool→ℕ) (arcs : atlas.Stored base.heap (locate es) room)
    (slots : Bool→Point→Bool→Option ℕ) (eqs : EqualityFields base.heap room slots (fun g => cells g A B)) :
    ∃ t,(spliceEntry d).Runs s t (entryTime d L.length) (s.size+4+L.length) ∧
      ∃ post : SplicePost base.heap t I d p L dir l r A B es xs slots,
        t.size≤s.size+L.length+(Capture.bankIds post.bank).length := by
  obtain rfl := data.points.symm
  have ok := data.ready.legal
  have skip : p∉xs.map Cell.point := fun hp => gone (by rw [Solo.retain_one ok legal hp,SharedHandle.Retained.unchanged];exact upperVertices_subset _ (mem_upperChain.mp legal.exposed))
  obtain ⟨th,src,public_⟩ := data.base_indexes shown
  obtain ⟨g,v,P,w,newIds,bank,id,fresh,valid,entry,al,cap,rows,keys,homes,shell,lo,hi,x,y,packet,lostL,lostR,oldRoom,pool,incSlots⟩ :=
    start_remove_runs ok legal skip s _ _ th _ src public_
      atlas room (atlas_extend data.ext arcs) slots (fun z q h f => Extends.read data.ext (eqs z q h f)) data.pivot xs
  have after : Extends s.heap w.heap := fun _ _ lk => al.lookup lk
  have gm : g.old∈cells d A B := (congrArg (fun ys => g.old∈ys) g.source).mpr (List.mem_append_right _ List.mem_cons_self)
  have pt := List.mem_map_of_mem (f:=Cell.point) (Retained.side_in gm)
  have oldAt_ : p∈(A++B).map Cell.point := g.point ▸ pt
  have back := arcs.backlink d g.old gm
  rw [g.point] at back
  have all := data.ext.trans after
  let m := Narrow (beforeCall w (locate es p) dir)
  have arg : Native.OpenInput base m xs pkt I dir l r A B es d p (xs.map Cell.point) :=
    ⟨data.ready,rfl,data.bases,after.chain data.chain,all,data.fresh,rfl,(show m.regs 1=w.reg 29 from rfl).trans (packet.trans data.packet),rfl⟩
  have absent := Discovery.packet_absent ok legal skip ex'
  obtain ⟨t,n,u,k,ids,old_,pre,post,run,heap,ext,pivot,ports,rem⟩ := source_runs w arg legal skip
    (fun q h => Extends.read after (data.blank q h)) absent ex shell (Extends.read all back) (Extends.read all (data.ready.indexed.refs p oldAt_).2.2.1)
  obtain ⟨samePre,sameOld,samePost⟩ := locate_split (data.ready.order d) g rem.split rem.point
  let ctx : RemovalModel.Context d base m u I dir l r A B es pre old_ post xs ids pkt := by
    obtain rfl := rem.point;exact ⟨arg,rem.split,legal,skip,rem.registered.output⟩
  have st : Transition d base m u k n I dir l r A B es pre old_ post xs ids pkt := by
    obtain rfl := rem.point;exact ⟨ctx,rem.spliced,rem.heap,rem.root,rem.clear⟩
  have newRows (z : Bool) : Capture.patched (fun g => cells g A B) d g.before xs g.after_ z=st.model.chain z := by
    simp only [Capture.patched,RemovalModel.Context.chain,RemovalModel.chain,samePre,samePost]
  have unshared (q) (hq : q∈xs) : st.model.src q=none := by
    cases h : st.model.src q with
    | none => rfl
    | some o =>
      obtain ⟨mem,eq,_,_⟩ := oldAt_some h
      exact (absent q hq (eq ▸ data.ready.side_points (!d) ▸ List.mem_map_of_mem (f:=Cell.point) mem)).elim
  have act := st.staged data.privateBases
  have keepRow {i row} (hi : i∈newIds) (lk : w.heap.lookup i=some row) : t.heap.lookup i=some row :=
    ext _ _ (st.foreign_row s.heap data.ext.keys data.chain.live (separate_nodes al _ hi) lk)
  have liveDir (g' : Bool) : SavedRows t g' (Capture.patched (fun g => cells g A B) d g.before xs g.after_ g') (bank g') := by
    apply savedRows_after (rows g') (fun e me _ lk => keepRow (homes g' e me) lk) _ (ports.banks g')
    intro c dest;rw [newRows] at dest
    exact extended_payload ext (st.after (Retained.side_in (st.model.cellSide g' ▸ dest)))
  have stable (q) (hq : q∈I.visible) := st.model.stable hq
  have lm : g.left.map st.model.loc=g.left.map (locate es) := List.map_congr_left fun z mem =>
    stable z (g.publicCut ▸ List.mem_append_left _ mem)
  have rm : g.right.map st.model.loc=g.right.map (locate es) := List.map_congr_left fun z mem =>
    stable z (g.publicCut ▸ List.mem_append_right _ (.tail _ mem))
  have full := Routine.seq_runs 5 entry run
  have size := al.size
  refine ⟨t,full.mono (by simp only [entryTime,List.length_map];rfl) ?_,
    ⟨g,v,id,fresh,valid,P,bank,st.model.loc,?_,liveDir,keys,stable,?_,?_,?_,?_,?_,?_,ports.packet.trans (packet.trans data.packet),rfl,?_,?_,?_,?_,?_,?_,?_,?_,fun c hc => data.fresh _ (List.mem_map_of_mem hc),?_,?_,?_,?_,?_,?_⟩,?_⟩
  · change w.size=s.size+newIds.length at size
    simp only [List.length_map];omega
  · rw [lm,rm]
    exact ⟨ports.guards.1.trans lo,ports.guards.2.1.trans hi,ports.guards.2.2.1.trans x,ports.guards.2.2.2.trans y,
      ports.lost.1.trans lostL,ports.lost.2.trans lostR,ports.roots.1,ports.roots.2,ports.returnPort.2.2,ports.returnPort.2.1,ports.returnPort.1⟩
  · refine ⟨⟨n.regs,t.heap⟩,rfl,?_⟩
    simpa only [newRows,←rem.point] using act.extends ext
  · have op : Retained.opposite d A B old_=none := by
      cases h : Retained.opposite d A B old_ with
      | none => rfl
      | some y =>
        obtain ⟨present,point⟩ := st.model.otherLives h
        have newPoint : old_.point∈st.model.next.points := by
          rw [Inputs.points,←act.left,←act.right];simp only [←List.toFinset_append,←List.map_append]
          exact List.mem_toFinset.mpr (point ▸ List.mem_map_of_mem (f:=Cell.point) present)
        apply False.elim
        exact gone (rem.point ▸ newPoint)
    refine ⟨n,?_,?_⟩
    · rw [rem.heap,op,Retire.kept_none,heap,sameOld,stable p legal.exposed]
    · simpa only [newRows,←rem.point] using act
  · intro q hq f
    have vp : q∈I.visible := g.publicCut ▸ (List.mem_append.mp hq).elim (List.mem_append_left _)
      (fun h => List.mem_append_right _ (.tail _ h))
    have sort : I.visible.Pairwise (fun a b => a.1<b.1) := upperChain_increasing I.points
    rw [g.publicCut] at sort
    have ne : q≠p := by
      obtain hp|hp := List.mem_append.mp hq
      · exact fun eq => ((List.pairwise_append.mp sort).2.2 _ hp p List.mem_cons_self).ne (congrArg Prod.fst eq)
      · exact fun eq => ((List.pairwise_cons.mp (List.pairwise_append.mp sort).2.1).1 q hp).ne (congrArg Prod.fst eq.symm)
    obtain ⟨o,mem,pt⟩ := List.mem_map.mp (st.model.oldVisible vp)
    have lives : o∈st.model.A'++st.model.B' := st.model.keepCell mem (fun h => ne (pt.symm.trans ((congrArg Cell.point h).trans rem.point)))
    have access := st.survivor_fields unshared vp (pt ▸ List.mem_map_of_mem (f:=Cell.point) lives) (fun h => ne (h.trans rem.point)) f
    obtain ⟨row,lk,_⟩ := fetch (data.ready.indexed.refs q (st.model.oldVisible vp)).2.2.1
    have was : read base.heap (locate es q) f=some (row f) := by simp [FingerTree.Code.read,lk]
    rw [stable q vp,was]
    exact Extends.read ext (by simpa only [stable q vp] using access.trans was)

  · intro i off f w rd
    exact Extends.read ext (st.private_read off rd)
  · intro c hm f nf w rd
    rw [samePre,samePost] at hm
    have src : c∈cells d A B := by
      rw [st.model.split];rcases List.mem_append.mp hm with h|h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (.tail _ h)
    have dst : c∈st.model.A'++st.model.B' := by
      apply Retained.side_in (d:=d);rw [st.model.cellSide,st.model.changed]
      simp only [List.mem_append] at hm ⊢;tauto
    exact Extends.read ext (st.source_aux (Retained.side_in src) dst f nf rd)
  · intro f
    exact Capture.near_geometry valid (g.source ▸ (data.ready.side_points d).trans (ok.side_canonical d)) (g.point.trans id.symm) f

  · exact ⟨room p true,g.point ▸ (arcs.slots d g.old gm).first,ports.oldRoom.trans oldRoom⟩
  · exact ⟨pool.nodup_iff.mpr al.nodup,pool.length_eq.trans_le cap,fun i hi hk =>
      separate_nodes al _ (pool.mem_iff.mp hi) (data.ext.keys hk)⟩
  · intro q hq
    rw [stable q hq,heap]
    exact pending_public st (st.model.oldVisible hq)
  · obtain ⟨b,f⟩ := st.field_old
    have own := f.shell d
    have here : (owners d old_ (Retained.opposite d A B old_)).atSide d=some old_ := by cases d <;> rfl
    rw [here] at own
    rw [stable p legal.exposed,heap,sameOld]
    exact ⟨pivot,rem.point ▸ own,st.original (Retained.side_in st.was)⟩
  · intro rooms raw at_ g'
    have oldS : Capture.Slots base.heap (locate es p) (room p) (atlas.data p) := g.point ▸ arcs.slots d g.old gm
    exact (ports.oldSlots g').trans ((incSlots g').trans (captured_word oldS at_ g'))
  · intro q hq
    exact ⟨st.model.loc_old hq,fun f => by rw [st.model.loc_old hq,heap];exact st.pending_fields unshared hq f⟩
  · intro c hc
    have freshAddr := st.model.run.fresh c hc (unshared c hc)
    rw [st.model.loc_new hc]
    exact ⟨fun h => freshAddr (all.keys h),fun h => freshAddr (al.listed _ (pool.mem_iff.mp h))⟩
  · intro c hc i hi
    have fresh := separate_nodes al i (pool.mem_iff.mp hi)
    obtain ⟨_,lk,_,_⟩ := (Chain.hasPayload data.chain hc).2
    exact ⟨fun eq => fresh (eq ▸ data.chain.live _ (List.mem_map_of_mem (f:=Cell.addr) hc)),
      fun eq => fresh (eq ▸ Finmap.mem_of_lookup_eq_some lk)⟩
  · intro c hc f hf
    have freshAddr := st.model.run.fresh c hc (unshared c hc)
    have installed := (st.model.run.rows c hc).freshFields (by simp [unshared c hc]) f hf
    have off {z : Cell} (mem : z∈A++B) : ids c≠z.addr := fun eq =>
      freshAddr (all.keys (eq ▸ Retained.read_live (Retained.payload_old data.ready mem).1))
    have foreign : ids c∉xs.map Cell.addr := fun m => freshAddr (after.keys (data.chain.live _ m))
    have hdr : ids c≠headers l r d := fun eq => freshAddr (all.keys (eq ▸ Retained.root_live data.ready (by cases d <;> simp [headers])))
    have away : ids c∉localAddrs (headers l r d) pre post xs := by
      intro hit;rcases List.mem_cons.mp hit with eq|m
      · exact hdr eq
      obtain ⟨z,hz,id⟩ := List.mem_map.mp m
      rcases List.mem_append.mp hz with before|new_
      · have orig : z∈cells d A B := by
          rw [rem.split];rcases List.mem_append.mp before with h|h
          · exact List.mem_append_left _ h
          · exact List.mem_append_right _ (.tail _ h)
        exact off (Retained.side_in orig) id.symm
      · exact foreign (id ▸ List.mem_map_of_mem (f:=Cell.addr) new_)
    rw [heap,st.model.loc_new hc,st.splice.field _ _ (.inl away) (.inl foreign) (.inl hdr)]
    exact installed
  · rw [heap,samePre,sameOld,samePost]
    exact detached_neighbors st.splice (st.model.split ▸ st.reg.thread d) (packet_apart st.model.input st.model.split)
  · intro q hq ne
    obtain ⟨o,mem,eq⟩ := List.mem_map.mp hq
    have alive := st.model.keepCell mem (fun h => ne (eq.symm.trans ((congrArg Cell.point h).trans rem.point)))
    refine ⟨st.model.loc_old hq,?_⟩
    intro f
    obtain ⟨row,lk,_⟩ := fetch (data.ready.indexed.refs q hq).2.2.1
    have was : read base.heap (locate es q) f=some (row f) := by simp [FingerTree.Code.read,lk]
    rw [was]
    exact Extends.read ext ((st.old_fields unshared hq (eq ▸ List.mem_map_of_mem (f:=Cell.point) alive)
      (fun same => ne (same.trans rem.point)) f).trans was)
  · intro word rd
    rw [heap,st.splice.field _ 0 (.inr (by decide)) (.inr (by decide)) (.inr (by decide))]
    exact st.model.run.patch.payload _ _ _ (.inl rfl) (Extends.read all rd)
  · intro c mc ne f mf word rd
    have kept := st.model.keepCell mc (fun eq => ne ((congrArg Cell.point eq).trans rem.point))
    exact Extends.read ext (st.source_aux mc kept f mf rd)
  · intro c mc
    obtain ⟨g',mem⟩ : ∃g',c∈cells g' A B :=
      (List.mem_append.mp mc).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
    have live := Retained.read_live (Retained.payload_old data.ready mc).1
    rw [heap,st.model.loc_old (List.mem_map_of_mem (f:=Cell.point) mc)]
    refine ⟨st.original mc,?_⟩
    rw [st.splice.field _ 2 (.inr (by decide)) (.inr (by decide)) (.inr (by decide))]
    apply st.model.run.fields _ _ _ (outside_packet (data:=st.model.input) live)
      (untouched_handle (data:=st.model.input) live ?_) (.inr (by decide))
      (Extends.read all (arcs.backlink g' c mem))
    intro q hq z hit
    cases (unshared q hq).symm.trans hit
  · have born : SharedHandle.Register.newCount st.model.src xs≤xs.length :=
      RemovalModel.newly_count _ _ ▸ List.length_filter_le ..
    have regSize := st.model.run.size
    change u.heap.keys.card=w.size+SharedHandle.Register.newCount st.model.src xs at regSize
    change w.size=s.size+newIds.length at size
    change t.size≤s.size+(xs.map Cell.point).length+(Capture.bankIds bank).length
    change t.heap.keys.card≤_
    rw [heap,st.splice.keys,List.length_map,pool.length_eq]
    omega

end DCH.Merger.Physical.PaperReplace
