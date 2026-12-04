<script lang="ts">
	let {
		name,
		size = 24
	}: {
		name:
			| 'sun'
			| 'moon'
			| 'volume'
			| 'volume-off'
			| 'bell'
			| 'bell-off'
			| 'arrow-down'
			| 'arrow-up'
			| 'arrow-up-right'
			| 'arrow-left'
			| 'arrow-right'
			| 'refresh'
			| 'code'
			| 'lock'
			| 'plus'
			| 'close'
			| 'check';
		size?: number;
	} = $props();
	const paths = {
		sun: 'M10 0h4v4h-4zM10 20h4v4h-4zM0 10h4v4H0zM20 10h4v4h-4zM3 3h3v3H3zM18 3h3v3h-3zM3 18h3v3H3zM18 18h3v3h-3zM8 6h8v2h2v8h-2v2H8v-2H6V8h2z',
		moon: 'M8 2h8v2h-4v2h-2v8h2v2h8v-4h2v6h-2v2h-4v2H8v-2H4v-2H2V8h2V4h4z',
		volume: 'M2 8h4V6h2V4h4v16H8v-2H6v-2H2zM15 8h2v8h-2zM18 4h2v2h2v12h-2v2h-2v-4h2V8h-2z',
		'volume-off':
			'M2 8h4V6h2V4h4v16H8v-2H6v-2H2zM15 8h2v2h2V8h2v2h-2v4h2v2h-2v-2h-2v2h-2v-2h2v-4h-2z',
		bell: 'M10 2h4v2h4v2h2v10h2v4H2v-4h2V6h2V4h4zM8 6v2H6v10h12V8h-2V6zM10 22h4v2h-4z',
		'bell-off':
			'M10 2h4v2h4v2h2v8h-2V8h-2V6h-6zM4 10h2v8h8v2H2v-4h2zM10 22h4v2h-4zM2 2h2v2h2v2h2v2h2v2h2v2h2v2h2v2h2v2h2v2h2v2h-4v-2h-2v-2h-2v-2h-2v-2h-2v-2H8v-2H6V8H4V6H2z',
		'arrow-down': 'M10 3h4v12h3v-3h3v4h-3v3h-3v3h-4v-3H7v-3H4v-4h3v3h3z',
		'arrow-up': 'M10 2h4v3h3v3h3v4h-3V9h-3v12h-4V9H7v3H4V8h3V5h3z',
		'arrow-up-right': 'M6 4h14v14h-3V9h-3v3h-3v3H8v3H5v3H2v-4h3v-3h3v-3h3V8h3V7H6z',
		'arrow-left': 'M10 4h4v3h-3v3h11v4H11v3h3v3h-4v-3H7v-3H4v-4h3V7h3z',
		'arrow-right': 'M10 4h4v3h3v3h3v4h-3v3h-3v3h-4v-3h3v-3H2v-4h11V7h-3z',
		refresh: 'M6 2h10v2h4v4h2V2h2v10H14v-2h5V7h-3V5H7v2H5v10h2v2h10v-2h3v3h-3v2H6v-2H3V6h3z',
		code: 'M6 5h4v3H7v3H4v2h3v3h3v3H6v-3H3v-3H0v-2h3V8h3zM14 5h4v3h3v3h3v2h-3v3h-3v3h-4v-3h3v-3h3v-2h-3V8h-3z',
		lock: 'M8 2h8v2h2v6h2v12H4V10h2V4h2zM10 5v2H9v3h6V7h-1V5zM7 13v6h10v-6z',
		plus: 'M10 3h4v7h7v4h-7v7h-4v-7H3v-4h7z',
		close: 'M4 4h4v4h4v4h4v4h4v4h-4v-4h-4v-4H8V8H4zM16 4h4v4h-4v4h-4V8h4zM8 12h4v4H8v4H4v-4h4z',
		check: 'M18 4h4v4h-4v4h-4v4h-4v4H6v-4H2v-4h4v4h4v-4h4V8h4z'
	};
</script>

<svg
	width={size}
	height={size}
	viewBox="0 0 24 24"
	fill="currentColor"
	aria-hidden="true"
	focusable="false"><path d={paths[name]} fill-rule="evenodd" /></svg
>

<style>
	svg {
		display: block;
		flex: none;
		shape-rendering: crispEdges;
	}
</style>
